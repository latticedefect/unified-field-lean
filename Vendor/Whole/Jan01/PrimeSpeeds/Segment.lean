import Vendor.Whole.Jan01.PrimeSpeeds.Speeds

/-!
# The amplituhedron of a segment: positivity is slower than light, its canonical form is twice the rapidity, and a prime's speed sits at `log p`

Tom, 2027-01-01: "amplitudehedron?". The tree's amplituhedron (`RH.PositiveGeometry`, `RH.ArkaniHamed`) reads its brackets as intervals of space-time (`bracket_eq_interval`, `loop_eq_interval`). Here is its smallest case, the segment of the projective line, with its two ends at the two light rays.

* **`brackets`**: for the point `Y = (1, v)` between the ends `(1, −1)` and `(1, 1)`, the brackets are `⟨lo Y⟩ = 1 + v`, `⟨Y hi⟩ = 1 − v`: the light-cone coordinates. **`positive_iff`**: `Y` is in the segment, both brackets positive, exactly when `|v| < 1`. **`boundary`**: the boundary is light, `v = ±1`.
* **`doppler_bracket`**: the ratio of the brackets is the Doppler factor, and its speed (`spd`) is `v`.
* `canon`, **`canonical_form`**: the canonical function `⟨lo hi⟩/(⟨lo Y⟩⟨Y hi⟩) = 2/(1 − v²)` is the derivative of `log ((1 + v)/(1 − v))`. **`canonical_coordinate`**: that is `2η`, twice the rapidity. **`prime_coordinates`**: the speed of `∏ p^(f p)` sits at the canonical coordinate `Σ f(p) log p`.

**What it teaches.** The segment between the two light rays is a positive geometry, positivity is being slower than light, and its canonical form is `d` of twice the rapidity. So the prime's speeds are points of it, and its canonical coordinate is the logarithm: the primes sit at `log p`, and a whole number's place is the sum of its primes' places.

**Triviality check.** Two brackets of the projective line and `d log`. The canonical form of a segment is Arkani-Hamed, Bai and Lam's; the speed map is a Cayley transform. New in the tree: the join to the speeds.

**What it is not.** The amplituhedron for `k ≥ 1`, `m = 4`, or loops; only the segment, `k = 1`, `m = 1`, `n = 2`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeSpeeds.Segment

open Real Filter Topology RH.PrimeSpeeds

/-- The bracket of two points of the projective line, the determinant of the two rows: `⟨u w⟩ = u₀ w₁ − u₁ w₀`. -/
def br (u w : Fin 2 → ℝ) : ℝ := u 0 * w 1 - u 1 * w 0

theorem br_eq (u w : Fin 2 → ℝ) : br u w = u 0 * w 1 - u 1 * w 0 := by
  rfl

/-- The two ends: the light going back and the light going forward. -/
def lo : Fin 2 → ℝ := ![1, -1]
def hi : Fin 2 → ℝ := ![1, 1]
/-- The point of the line at the speed `v`. -/
def pt (v : ℝ) : Fin 2 → ℝ := ![1, v]

/-- **The brackets are the light-cone coordinates**: `⟨lo Y⟩ = 1 + v`, `⟨Y hi⟩ = 1 − v`, `⟨lo hi⟩ = 2`. -/
theorem brackets (v : ℝ) : br lo (pt v) = 1 + v ∧ br (pt v) hi = 1 - v ∧ br lo hi = 2 := by
  simp only [br_eq, lo, hi, pt, Matrix.cons_val_zero, Matrix.cons_val_one]; refine ⟨by ring, by ring, by norm_num⟩

/-- **Positivity is slower than light**: `Y` is in the segment, both brackets positive, exactly when `|v| < 1`. -/
theorem positive_iff (v : ℝ) : (0 < br lo (pt v) ∧ 0 < br (pt v) hi) ↔ |v| < 1 := by
  rw [(brackets v).1, (brackets v).2.1, abs_lt]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The boundary is light: a bracket vanishes exactly at `v = ±1`. -/
theorem boundary (v : ℝ) : (br lo (pt v) = 0 ↔ v = -1) ∧ (br (pt v) hi = 0 ↔ v = 1) := by
  rw [(brackets v).1, (brackets v).2.1]; constructor <;> constructor <;> intro h <;> linarith

/-- **The ratio of the brackets is the Doppler factor**, and the speed of it is `v`. -/
theorem doppler_bracket {v : ℝ} (hv : |v| < 1) : 0 < br lo (pt v) / br (pt v) hi ∧ spd (br lo (pt v) / br (pt v) hi) = v := by
  rw [(brackets v).1, (brackets v).2.1]; exact spd_surj hv

/-- The canonical function of the segment, `⟨lo hi⟩/(⟨lo Y⟩⟨Y hi⟩)`. -/
def canon (v : ℝ) : ℝ := br lo hi / (br lo (pt v) * br (pt v) hi)

theorem canon_eq (v : ℝ) : canon v = 2 / (1 - v ^ 2) := by
  rw [canon, (brackets v).1, (brackets v).2.1, (brackets v).2.2]; congr 1; ring

/-- **The canonical form is `d log` of the Doppler factor**, twice `d` of the rapidity: on `|v| < 1` the canonical function is the derivative of `log ((1 + v)/(1 − v))`. -/
theorem canonical_form {v : ℝ} (hv : |v| < 1) : HasDerivAt (fun v => log ((1 + v) / (1 - v))) (canon v) v := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hv
  have ha : 0 < 1 + v := by linarith
  have hb : 0 < 1 - v := by linarith
  have h := ((hasDerivAt_id v).const_add 1).log ha.ne' |>.sub (((hasDerivAt_id v).const_sub 1).log hb.ne')
  have e : (fun v => log ((1 + v) / (1 - v))) =ᶠ[𝓝 v] fun w => log (1 + w) - log (1 - w) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds (by simpa using ha : (0 : ℝ) < 1 + v),
      (isOpen_lt continuous_const (continuous_const.sub continuous_id)).mem_nhds (by simpa using hb : (0 : ℝ) < 1 - v)] with w hw1 hw2
    exact log_div hw1.ne' hw2.ne'
  refine (h.congr_of_eventuallyEq e).congr_deriv ?_
  have hne : 1 - v ^ 2 ≠ 0 := by nlinarith
  rw [canon_eq]; simp only [id]; field_simp; ring

/-- **The canonical coordinate is twice the rapidity**: at the point of the Doppler factor `x`, `log ((1 + v)/(1 − v)) = log x = 2 η(x)`. -/
theorem canonical_coordinate {x : ℝ} (hx : 0 < x) : log ((1 + spd x) / (1 - spd x)) = 2 * RH.BoostRotation.rapidity x := by
  have h1 : x + 1 ≠ 0 := by linarith
  have e : (1 + spd x) / (1 - spd x) = x := by rw [spd]; field_simp; ring
  rw [e, RH.BoostRotation.rapidity]; ring

/-- **A prime's speed sits at `log p`**, and the speed of `n` at `Σ_p v_p(n) log p`: the canonical coordinate of the segment adds over the primes. -/
theorem prime_coordinates (f : Nat.Primes →₀ ℤ) :
    log ((1 + spd (num f : ℝ)) / (1 - spd (num f : ℝ))) = f.sum fun p k => k * log (p : ℕ) := by
  have hpos : (0 : ℝ) < (num f : ℝ) := by exact_mod_cast num_pos f
  rw [canonical_coordinate hpos, RH.BoostRotation.rapidity, num_eq]
  push_cast
  rw [mul_div_cancel₀ _ two_ne_zero, Finsupp.prod, Real.log_prod (fun p _ => zpow_ne_zero _ (by exact_mod_cast p.2.ne_zero)), Finsupp.sum]
  exact Finset.sum_congr rfl fun p _ => Real.log_zpow _ _

end RH.PrimeSpeeds.Segment
