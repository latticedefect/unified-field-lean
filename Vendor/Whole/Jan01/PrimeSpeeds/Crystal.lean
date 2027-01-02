import Vendor.Whole.Jan01.PrimeSpeeds.Speeds
import Definitions.Def_RH_Lattice_ThermoPacking

/-!
# The crystal's net flow `5/7`, and the speed of a walk with `q + 1` neighbours

Tom, 2027-01-01: "I think I clocked that pattern and realted it to crystal structures at the start", "Add it".

**What was there.** Tom's derivation chain, §D.5.3A, dated 19 January 2026 (`docs/DERIVATION_CHAIN_CLEAN.md`): six channels downstream, one upstream, "Net forward flow: 5/7". §0.2.4: the contact numbers of the crystal sit between twin primes, `6` between `5` and `7`, `12` between `11` and `13`. §0.2A: `11/12 = (Z_A − 1)/Z_A`, one of twelve channels blocked.
In the tree: `velocity` (`YangMills.SurfaceGravity`), the crystal's twelve first neighbours `cuboct` (`Thermo47.cuboct`), the twins round 6 and 12 (`RH.RootTriangle.twins_round_six`, `twins_round_twelve`).

* **`crystal_flow`**: the net flow of six forward and one back is `5/7`. It is the tree's velocity of the pair `6`, `1`, the speed of the number 6, and the speeds of the primes 2 and 3 put together by Einstein's rule.
* **`twin_speeds`**: the twin primes round 6 and round 12 are the two halves of a speed, `5/7` and `11/13`; from one to the other is the boost of the prime 2.
* **`forward_less_back`**: with `q + 1` neighbours, one of them the way back, the share of the ways out less that of the way back is `(q − 1)/(q + 1)`, the speed of `q`. `twelve_neighbours`: `11/12 − 1/12 = 5/6` is the speed of the prime 11; `six_neighbours`: `2/3`, that of 5.
* **`walk_mean`**, **`walk_speed`**: a walk that goes out with the chance `q/(q + 1)`, back with `1/(q + 1)`, and out for certain from its start: after `n` steps its mean distance is `n` times the speed of `q`, up to at most `2q/(q² − 1)`. So its speed is that of `q`. This is the distance from the start of the plain walk on the network in which every place has `q + 1` neighbours and no loop closes, the network of a prime `q`.
* **`crystal_square`**, **`crystal_stops`**: on the crystal itself, with its twelve steps, the mean square of the distance after `n` steps is `2n`, so the mean square of distance over time is `2/n` and goes to zero. `crystal_no_flow`: the twelve steps add up to nothing.

**What it teaches.** The ratio is what goes forward less what comes back, over all. A crystal has it in the count of its neighbours. It has it as a speed only where a flow is kept in one direction: the plain walk on the crystal comes to rest, because its loops close, and the plain walk on the prime's network does not, because there no loop does.

**Triviality check.** The first three are arithmetic. The walk's speed is classical (the drift of the walk on a regular tree); the proof is the harmonic function `q^(−d)`, which bounds the number of returns. The mean square is that the twelve steps have length² 2.

**What it is not.** The split six to one is put in by hand in the derivation chain, and here. The walk is given here by its distance; `Network.lean` proves that this is the distance of Hecke's walk on the covers, and of the plain walk on every tree. Nothing joins the crystal to the prime's network but the number of neighbours. The chain's `(5/7)^47` and `φ^(−47)` differ by a factor of about 900 and are not one number.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeSpeeds.Crystal

open YangMills.SurfaceGravity RH.PrimeSpeeds Finset Filter Topology

/-! ## 1. Six forward and one back -/

/-- **The crystal's net flow.** Six channels forward and one back: the net flow is `5/7`, the velocity of the pair `6`, `1`, the speed of the number 6, and the speeds of the primes 2 and 3 together. -/
theorem crystal_flow : ((6 : ℝ) - 1) / 7 = 5 / 7 ∧ velocity 6 1 = 5 / 7 ∧ spd (6 : ℝ) = 5 / 7 ∧ (spd (2 : ℝ) + spd 3) / (1 + spd (2 : ℝ) * spd 3) = 5 / 7 := by
  norm_num [velocity, spd]

/-- **The twin primes round the crystal's numbers are its speeds**: `5/7` round 6 and `11/13` round 12, and the boost of the prime 2 takes the first to the second. -/
theorem twin_speeds : (Nat.Prime 5 ∧ Nat.Prime 7 ∧ spd (6 : ℚ) = 5 / 7) ∧ (Nat.Prime 11 ∧ Nat.Prime 13 ∧ spd (12 : ℚ) = 11 / 13) ∧
    spd (12 : ℚ) = (spd 6 + spd 2) / (1 + spd (6 : ℚ) * spd 2) := by norm_num [spd]

/-- **Forward less back is the speed**: of `q + 1` neighbours `q` are out and one is back. -/
theorem forward_less_back (q : ℝ) : q / (q + 1) - 1 / (q + 1) = spd q := by rw [spd, sub_div]

theorem twelve_neighbours : (11 : ℝ) / 12 - 1 / 12 = spd 11 ∧ spd (11 : ℝ) = 5 / 6 := by norm_num [spd]

theorem six_neighbours : (5 : ℝ) / 6 - 1 / 6 = spd 5 ∧ spd (5 : ℝ) = 2 / 3 := by norm_num [spd]

/-! ## 2. The walk with `q + 1` neighbours -/

/-- One step of the walk, on functions of the distance: from `0` to `1`; from `k + 1` out with the chance `q/(q + 1)`, back with `1/(q + 1)`. -/
def out (q : ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun f k := match k with
    | 0 => f 1
    | k + 1 => (q * f (k + 2) + f k) / (q + 1)
  map_add' f g := by ext k; cases k <;> simp [mul_add, add_div]; ring
  map_smul' c f := by ext k; cases k <;> simp; ring

/-- The mean of `f` of the distance after `n` steps from the start. -/
def mean (q : ℝ) (n : ℕ) (f : ℕ → ℝ) : ℝ := (out q ^ n) f 0

theorem mean_zero (q : ℝ) (f : ℕ → ℝ) : mean q 0 f = f 0 := rfl
theorem mean_succ (q : ℝ) (n : ℕ) (f : ℕ → ℝ) : mean q (n + 1) f = mean q n (out q f) := by rw [mean, pow_succ]; rfl
theorem mean_add (q : ℝ) (n : ℕ) (f g : ℕ → ℝ) : mean q n (f + g) = mean q n f + mean q n g := by simp [mean]
theorem mean_smul (q : ℝ) (n : ℕ) (c : ℝ) (f : ℕ → ℝ) : mean q n (c • f) = c * mean q n f := by simp [mean]

theorem mean_const {q : ℝ} (hq : 0 < q) (n : ℕ) (c : ℝ) : mean q n (fun _ => c) = c := by
  have h1 : q + 1 ≠ 0 := by linarith
  have h : out q (fun _ => c) = fun _ => c := by
    ext k; cases k
    · rfl
    · show (q * c + c) / (q + 1) = c
      field_simp
  induction n with
  | zero => rfl
  | succ n ih => rw [mean_succ, h, ih]

theorem mean_nonneg {q : ℝ} (hq : 0 < q) (n : ℕ) : ∀ f : ℕ → ℝ, (∀ k, 0 ≤ f k) → 0 ≤ mean q n f := by
  induction n with
  | zero => exact fun f h => h 0
  | succ n ih =>
    intro f h
    rw [mean_succ]
    refine ih _ fun k => ?_
    cases k with
    | zero => exact h 1
    | succ k => exact div_nonneg (add_nonneg (mul_nonneg hq.le (h _)) (h _)) (by linarith)

/-- The distance. -/
def dist : ℕ → ℝ := fun k => k
/-- To be at the start. -/
def home : ℕ → ℝ := fun k => if k = 0 then 1 else 0

theorem out_dist {q : ℝ} (hq : 0 < q) : out q dist = dist + (fun _ => spd q) + (1 - spd q) • home := by
  have h1 : q + 1 ≠ 0 := by linarith
  ext k; cases k with
  | zero => simp [out, dist, home]
  | succ k => simp [out, dist, home, spd]; field_simp; ring

/-- The mean number of times at the start before the step `n`. -/
def visits (q : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, mean q i home

theorem mean_dist {q : ℝ} (hq : 0 < q) (n : ℕ) : mean q n dist = n * spd q + (1 - spd q) * visits q n := by
  induction n with
  | zero => simp [mean_zero, dist, visits]
  | succ n ih =>
    rw [mean_succ, out_dist hq, mean_add, mean_add, mean_smul, mean_const hq, ih, visits, visits, sum_range_succ]
    push_cast; ring

/-- `q^(−d)`: the walk keeps its mean away from the start. -/
def pot (q : ℝ) : ℕ → ℝ := fun k => (q⁻¹) ^ k

theorem out_pot {q : ℝ} (hq : 0 < q) : out q (pot q) = pot q + (-(1 - q⁻¹)) • home := by
  have h1 : q + 1 ≠ 0 := by linarith
  have h2 := hq.ne'
  ext k; cases k with
  | zero => simp [out, pot, home]
  | succ k => simp [out, pot, home, pow_succ]; field_simp; ring

/-- **The walk comes back at most `q/(q − 1)` times**, its start counted. -/
theorem visits_le {q : ℝ} (hq : 1 < q) (n : ℕ) : 0 ≤ visits q n ∧ visits q n ≤ q / (q - 1) := by
  have h0 : 0 < q := by linarith
  have key : mean q n (pot q) = 1 - (1 - q⁻¹) * visits q n := by
    induction n with
    | zero => simp [mean_zero, pot, visits]
    | succ n ih => rw [mean_succ, out_pot h0, mean_add, mean_smul, ih, visits, visits, sum_range_succ]; ring
  have hp := mean_nonneg h0 n (pot q) fun k => pow_nonneg (inv_nonneg.2 h0.le) k
  refine ⟨sum_nonneg fun i _ => mean_nonneg h0 i _ fun k => by unfold home; split_ifs <;> norm_num, ?_⟩
  have h3 : 0 < q - 1 := by linarith
  have e : 1 - q⁻¹ = (q - 1) / q := by field_simp
  rw [key, e] at hp
  have h4 : (q - 1) / q * visits q n ≤ 1 := by linarith
  rw [le_div_iff₀ h3]
  rw [div_mul_eq_mul_div, div_le_one h0] at h4
  linarith

/-- **The mean distance after `n` steps is `n` times the speed of `q`**, up to at most `2q/(q² − 1)`. -/
theorem walk_mean {q : ℝ} (hq : 1 < q) (n : ℕ) : n * spd q ≤ mean q n dist ∧ mean q n dist ≤ n * spd q + 2 * q / (q ^ 2 - 1) := by
  have h0 : 0 < q := by linarith
  have h1 : 0 < q - 1 := by linarith
  obtain ⟨a, b⟩ := visits_le hq n
  have e : 1 - spd q = 2 / (q + 1) := by rw [spd]; field_simp; ring
  have e2 : 2 / (q + 1) * (q / (q - 1)) = 2 * q / (q ^ 2 - 1) := by
    rw [div_mul_div_comm]; congr 1; ring
  have h2 : 0 ≤ 2 / (q + 1) := by positivity
  rw [mean_dist h0, e, ← e2]
  exact ⟨by linarith [mul_nonneg h2 a], by linarith [mul_le_mul_of_nonneg_left b h2]⟩

/-- **The walk with `q + 1` neighbours has the speed of `q`**: `(q − 1)/(q + 1)`. -/
theorem walk_speed {q : ℝ} (hq : 1 < q) : Tendsto (fun n : ℕ => mean q n dist / n) atTop (𝓝 (spd q)) := by
  have h : Tendsto (fun n : ℕ => spd q + 2 * q / (q ^ 2 - 1) / (n : ℝ)) atTop (𝓝 (spd q + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_ <;> filter_upwards [eventually_gt_atTop 0] with n hn
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn', mul_comm]; exact (walk_mean hq n).1
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne', mul_comm (spd q)]; exact (walk_mean hq n).2

/-- At a prime, and at the crystal's twelve neighbours: `5/6`. -/
theorem walk_twelve : Tendsto (fun n : ℕ => mean 11 n dist / n) atTop (𝓝 (5 / 6)) := by
  rw [← twelve_neighbours.2]; exact walk_speed (by norm_num)

/-! ## 3. The walk on the crystal -/

open Thermo47 (cuboct)

/-- One step of the plain walk on the crystal, on functions of the place: the mean over the twelve neighbours. -/
def hop (f : ℤ × ℤ × ℤ → ℝ) : ℤ × ℤ × ℤ → ℝ := fun x => (∑ s ∈ cuboct, f (x + s)) / 12

/-- The mean of `f` after `n` steps from the origin. -/
def cmean (n : ℕ) (f : ℤ × ℤ × ℤ → ℝ) : ℝ := (hop^[n] f) 0

/-- The square of the distance from the origin. -/
def sq : ℤ × ℤ × ℤ → ℝ := fun x => (x.1 : ℝ) ^ 2 + (x.2.1 : ℝ) ^ 2 + (x.2.2 : ℝ) ^ 2

/-- **The twelve steps of the crystal add up to nothing.** -/
theorem crystal_no_flow : ∑ s ∈ cuboct, s = 0 := by rfl

theorem hop_sq (c : ℝ) : hop (fun x => sq x + c) = fun x => sq x + (c + 2) := by
  have a0 : (cuboct.card : ℤ) = 12 := by decide +kernel
  have a1 : ∑ s ∈ cuboct, s.1 = 0 := by decide +kernel
  have a2 : ∑ s ∈ cuboct, s.2.1 = 0 := by decide +kernel
  have a3 : ∑ s ∈ cuboct, s.2.2 = 0 := by decide +kernel
  have a4 : ∑ s ∈ cuboct, (s.1 ^ 2 + s.2.1 ^ 2 + s.2.2 ^ 2) = 24 := by decide +kernel
  have b0 : (cuboct.card : ℝ) = 12 := by exact_mod_cast a0
  have b1 : ∑ s ∈ cuboct, (s.1 : ℝ) = 0 := by exact_mod_cast a1
  have b2 : ∑ s ∈ cuboct, (s.2.1 : ℝ) = 0 := by exact_mod_cast a2
  have b3 : ∑ s ∈ cuboct, (s.2.2 : ℝ) = 0 := by exact_mod_cast a3
  have b4 : ∑ s ∈ cuboct, ((s.1 : ℝ) ^ 2 + (s.2.1 : ℝ) ^ 2 + (s.2.2 : ℝ) ^ 2) = 24 := by exact_mod_cast a4
  funext x
  have e : ∀ s : ℤ × ℤ × ℤ, sq (x + s) + c = (sq x + c) + 2 * x.1 * s.1 + 2 * x.2.1 * s.2.1 + 2 * x.2.2 * s.2.2 + ((s.1 : ℝ) ^ 2 + (s.2.1 : ℝ) ^ 2 + (s.2.2 : ℝ) ^ 2) := fun s => by
    simp only [sq, Prod.fst_add, Prod.snd_add]; push_cast; ring
  simp only [hop, e, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at b4 ⊢
  rw [b0, b1, b2, b3, b4]; ring

/-- **On the crystal the mean square of the distance after `n` steps is `2n`.** -/
theorem crystal_square (n : ℕ) : cmean n sq = 2 * n := by
  have h : ∀ (n : ℕ) (c : ℝ), (hop^[n] fun x => sq x + c) = fun x => sq x + (c + 2 * n) := fun n => by
    induction n with
    | zero => intro c; simp
    | succ n ih => intro c; rw [Function.iterate_succ_apply, hop_sq, ih]; funext x; push_cast; ring
  have h0 := h n 0
  simp only [add_zero, zero_add] at h0
  have h1 : (hop^[n] sq) = fun x => sq x + 2 * n := h0
  rw [cmean, h1]; simp [sq]

/-- **So the walk on the crystal comes to rest**: the mean square of distance over time goes to zero. -/
theorem crystal_stops : Tendsto (fun n : ℕ => cmean n sq / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  refine (tendsto_const_div_atTop_nhds_zero_nat 2).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [crystal_square]; field_simp

end RH.PrimeSpeeds.Crystal
