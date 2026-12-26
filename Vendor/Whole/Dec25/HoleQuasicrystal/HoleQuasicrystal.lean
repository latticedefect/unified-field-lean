import Vendor.Whole.Dec24.GravityLaw.MyersPerryVacuum.HorizonFunction
import Vendor.Whole.Dec24.GravityLaw.MyersPerryVacuum.Vacuum
import Vendor.Whole.Dec25.VortexJoins.RicciHomothety
import Vendor.Whole.Dec13.PhaseIndependence.PrimeTouch
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The horizon of a spinning hole in higher dimensions is a quasicrystal in time

Tom, 2026-12-25: "ricci flow on higher dimensional myser perry blackholes... periodicitic quasi crystal, but time is complex spiral bulk spin
direction, and then some sort of fractal from plank to universe side, time dilation can appear it doesn't move".

A Myers–Perry hole in `2n + 2` dimensions turns in `n` planes, at its horizon at the rates `Ω₁, …, Ωₙ` (`mpOm`). The direction of time that belongs to the
horizon is `∂_t + Σ Ωᵢ ∂_φᵢ` (`quad_generator`, `omega_unique`): while time runs, all the angles run. On the torus of the angles it is a **spiral**,
`t ↦ (Ω₁ t, …, Ωₙ t)`.

* **It does not move.** `stands_still`: the metric is a fixed point of the Ricci flow, in every even dimension, for all spins. `every_size`: so is every
  rescaling of it. **`clock_stops`**: on the horizon the clock carried along the spiral does not advance at all, though the spiral runs.
* **Every spiral is a hole.** `every_spiral_occurs`: for any rates `Ω` in any number `n ≥ 1` of planes there is a hole whose outer horizon turns at
  `κ Ω`, `κ > 0`.
* **Crystal or quasicrystal.** `closes`: with two planes whose rates are commensurate the spiral closes, a period. **`fills`**, `never_closes`: if they are
  not, it never closes and comes arbitrarily near every point of the torus. `returns`: in every dimension and for all rates it returns, at arbitrarily
  late times, as near as one likes to where it started. Never the same, always nearly the same: a quasicrystal in time.
* **The same at every scale.** `golden_inflation`, **`golden_every_scale`**: at the golden ratio of the rates, making time `φ` times longer is an automorphism of
  the torus, `(x, y) ↦ (y, x + y)`, the matrix of Fibonacci and of Penrose's tiles (`RH.PenroseTiles.inflate_eq_sq`). So the spiral looks the same at the times
  `φⁿ t`, for every `n`. `golden_almost_period`: it nearly returns after `Fₙ` turns, missing by `2π ψⁿ`, `|ψ| < 1`.
* **`golden_hole`**: one hole in six dimensions with all of this.
* **`prime_hole`**: for any two or more primes there is a hole that turns at rates proportional to their logarithms, and its spiral never closes, by unique
  factorisation. Its phases `e^{i t log p}` are those of Euler's product at `s = σ + it`.

**Triviality check.** `stands_still` is one line on `mpMetric_isVacuum`. `fills` is the irrational rotation of the circle, `golden_every_scale` is `φ² = φ + 1`.
What is not by construction: that every spiral is the horizon of an actual vacuum hole, with that horizon the outer one, and that the rates are read
off the metric by the tree's `omega_unique`.

What is not here. **Complex time**: the period in imaginary time that goes with the horizon's temperature is not used; the spiral is in real time. **From the Planck
length to the universe**: `every_size` and `golden_every_scale` say that nothing in these equations chooses a size; they do not say that nature repeats a
pattern from one to the other, and nothing here is evidence for that. `fills` is for two planes; for more it needs Kronecker's theorem. "Quasicrystal" is the
mathematical word (a line of irrational slope in a torus); no claim that a hole is made of anything.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HoleQuasicrystal

open RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.MyersPerryVacuum RH.VortexJoins
open Real Filter Topology Set
open scoped goldenRatio

variable {n : ℕ}

/-! ## 1. It does not move -/

/-- **A Myers–Perry hole stands still under the Ricci flow**, in every even dimension and for all spins. -/
theorem stands_still (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) :
    IsRicciFlow (fun _ => mpMetric μ a c) univ (mpDomain μ a c) :=
  (isRicciFlow_const_iff univ_nonempty).2 (mpMetric_isVacuum μ a c)

/-- **So does the same hole at every other size.** -/
theorem every_size (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) {s : ℝ} (hs : s ≠ 0) :
    IsRicciFlow (fun _ => s • mpMetric μ a c) univ (mpDomain μ a c) :=
  (isRicciFlow_const_iff univ_nonempty).2 fun p hp k j => by rw [ricci_smul hs]; exact mpMetric_isVacuum μ a c p hp k j

/-- **On the horizon the clock along the spiral stops**: the direction `∂_t + Σ Ωᵢ ∂_φᵢ` has length `0` there. -/
theorem clock_stops {μ : ℝ} {a : Fin n → ℝ} {r : ℝ} (hr : r ≠ 0) (hh : horizonFn μ a r = 0) (c : SphereChart n)
    {p : Coord (2 + (n + n))} (hp : lat p ∈ c.W) (hpr : p (iR n) = r) : quad (mpMetric μ a c) p (orbit 1 (mpOm a r)) = 0 := by
  subst hpr
  exact (generator_null_iff μ a c hp hr).2 hh

/-! ## 2. Every spiral is a hole -/

/-- The circle of an angle. -/
abbrev Circ := AddCircle (2 * π)

instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The spiral of the rates `Ω` on the torus of the angles. -/
def spiral (Ω : Fin n → ℝ) (t : ℝ) : Fin n → Circ := fun i => ((Ω i * t : ℝ) : Circ)

theorem spiral_zero (Ω : Fin n → ℝ) : spiral Ω 0 = 0 := by
  funext i; simp [spiral]

theorem spiral_add (Ω : Fin n → ℝ) (s t : ℝ) : spiral Ω (s + t) = spiral Ω s + spiral Ω t := by
  funext i; simp [spiral, mul_add]

theorem spiral_sub (Ω : Fin n → ℝ) (s t : ℝ) : spiral Ω (s - t) = spiral Ω s - spiral Ω t := by
  funext i; simp [spiral, mul_sub]

/-- Every rate up to `½` is that of a spin at the radius `1`. -/
theorem exists_spin {w : ℝ} (hw : |w| ≤ 1 / 2) : ∃ a : ℝ, -a / (1 ^ 2 + a ^ 2) = w ∧ a ^ 2 ≤ 1 := by
  have hw2 : w ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq' (by linarith [neg_abs_le w, abs_nonneg w] : -(1 / 2) ≤ |w|) hw
    rw [sq_abs] at this; linarith
  rcases eq_or_ne w 0 with rfl | h0
  · exact ⟨0, by simp, by norm_num⟩
  · have hD : 0 ≤ 1 - 4 * w ^ 2 := by linarith
    obtain ⟨s, hs⟩ : ∃ s, s = √(1 - 4 * w ^ 2) := ⟨_, rfl⟩
    have hs2 : s ^ 2 = 1 - 4 * w ^ 2 := by rw [hs]; exact Real.sq_sqrt hD
    have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
    have hs1 : s ≤ 1 := by nlinarith [sq_nonneg w]
    -- the smaller root of `w a² + a + w = 0`
    refine ⟨-(1 - s) / (2 * w), ?_, ?_⟩
    · have hd : (1 : ℝ) ^ 2 + (-(1 - s) / (2 * w)) ^ 2 ≠ 0 := by positivity
      rw [div_eq_iff hd]
      field_simp
      linear_combination -hs2
    · rw [div_pow, div_le_one (by positivity)]
      nlinarith

/-- **Every spiral is the horizon of a hole.** For any rates `Ω` in `n ≥ 1` planes there are spins `a`, a mass `μ > 0` and a factor `κ > 0` such that `r = 1` is the
outer horizon of the Myers–Perry hole and it turns at the rates `κ Ωᵢ`. -/
theorem every_spiral_occurs (hn : 0 < n) (Ω : Fin n → ℝ) : ∃ (μ κ : ℝ) (a : Fin n → ℝ), 0 < μ ∧ 0 < κ ∧ horizonFn μ a 1 = 0 ∧
    (∀ r, 1 < r → 0 < horizonFn μ a r) ∧ mpOm a 1 = fun i => κ * Ω i := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, |Ω i| := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; exact Finset.sum_nonneg fun i _ => abs_nonneg _
  have hκ : 0 < 1 / (2 * (S + 1)) := by positivity
  have hw : ∀ i, |1 / (2 * (S + 1)) * Ω i| ≤ 1 / 2 := fun i => by
    have h1 : |Ω i| ≤ S := by rw [hS]; exact Finset.single_le_sum (f := fun i => |Ω i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    rw [abs_mul, abs_of_pos hκ, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  choose a ha ha1 using fun i => exists_spin (hw i)
  have hP : ∀ r : ℝ, 0 < r → 0 < ∏ i, (r ^ 2 + a i ^ 2) := fun r hr => Finset.prod_pos fun i _ => by positivity
  refine ⟨∏ i, (1 ^ 2 + a i ^ 2), 1 / (2 * (S + 1)), a, hP 1 one_pos, hκ, by simp [horizonFn], fun r hr => ?_, funext fun i => ha i⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have h1 : ∏ i, (r * (1 ^ 2 + a i ^ 2)) < ∏ i, (r ^ 2 + a i ^ 2) :=
    Finset.prod_lt_prod_of_nonempty (fun i _ => by positivity) (fun i _ => by
      have := ha1 i
      nlinarith [mul_pos (sub_pos.2 hr) (by linarith : 0 < r - a i ^ 2)]) hne
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  have h2 : r ≤ r ^ n := le_self_pow₀ hr.le hn.ne'
  have h3 := mul_le_mul_of_nonneg_right h2 (hP 1 one_pos).le
  unfold horizonFn
  linarith

/-! ## 3. Crystal or quasicrystal -/

theorem coe_zero_iff (x : ℝ) : ((x : ℝ) : Circ) = 0 ↔ ∃ k : ℤ, x = k * (2 * π) := by
  rw [AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, eq_comm]

/-- **Commensurate rates, a crystal**: the spiral closes. -/
theorem closes {w₁ w₂ : ℝ} (h2 : w₂ ≠ 0) (h : ¬Irrational (w₁ / w₂)) : ∃ t : ℝ, t ≠ 0 ∧ spiral ![w₁, w₂] t = 0 := by
  rw [Irrational, not_not] at h
  obtain ⟨q, hq⟩ := h
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hpi := Real.pi_ne_zero
  refine ⟨q.den * (2 * π) / w₂, by positivity, ?_⟩
  have e : w₁ = q * w₂ := by rw [hq]; field_simp
  funext i
  fin_cases i
  · refine (coe_zero_iff _).2 ⟨q.num, ?_⟩
    show w₁ * (q.den * (2 * π) / w₂) = _
    have hn : (q.num : ℝ) = q * q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
    rw [e, hn]
    field_simp
  · refine (coe_zero_iff _).2 ⟨q.den, ?_⟩
    show w₂ * (q.den * (2 * π) / w₂) = _
    push_cast
    field_simp

/-- **Incommensurate rates**: the spiral never closes. -/
theorem never_closes {w₁ w₂ : ℝ} (h : Irrational (w₁ / w₂)) {t : ℝ} (ht : spiral ![w₁, w₂] t = 0) : t = 0 := by
  by_contra h0
  have hw : w₂ ≠ 0 := by rintro rfl; simp at h
  obtain ⟨k, hk⟩ := (coe_zero_iff _).1 (congrFun ht 0)
  obtain ⟨l, hl⟩ := (coe_zero_iff _).1 (congrFun ht 1)
  change w₁ * t = k * (2 * π) at hk
  change w₂ * t = l * (2 * π) at hl
  refine h ⟨(k : ℚ) / l, ?_⟩
  push_cast
  have hpi := Real.pi_ne_zero
  have e1 : w₁ / w₂ = w₁ * t / (w₂ * t) := (mul_div_mul_right _ _ h0).symm
  rw [e1, hk, hl, mul_div_mul_right _ _ (mul_ne_zero two_ne_zero hpi)]

/-- **Incommensurate rates, a quasicrystal**: the spiral comes arbitrarily near every point of the torus. -/
theorem fills {w₁ w₂ : ℝ} (h : Irrational (w₁ / w₂)) : DenseRange (spiral ![w₁, w₂]) := by
  have hw1 : w₁ ≠ 0 := by rintro rfl; simp at h
  have hpi := Real.pi_ne_zero
  have h' : Irrational (2 * π * (w₂ / w₁) / (2 * π)) := by
    rw [mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hpi), ← inv_div]
    exact h.inv
  have hd : DenseRange fun k : ℤ => k • ((2 * π * (w₂ / w₁) : ℝ) : Circ) := AddCircle.denseRange_zsmul_coe_iff.2 h'
  intro v
  obtain ⟨x, hx⟩ : ∃ x : ℝ, ((x : ℝ) : Circ) = v 0 := QuotientAddGroup.mk_surjective (v 0)
  obtain ⟨g, hg⟩ : ∃ g : Circ → Fin 2 → Circ, g = fun y => ![v 0, ((w₂ / w₁ * x : ℝ) : Circ) + y] := ⟨_, rfl⟩
  have cg : Continuous g := by
    rw [hg]
    refine continuous_pi fun i => ?_
    fin_cases i
    · show Continuous fun _ : Circ => v 0
      exact continuous_const
    · show Continuous fun y : Circ => ((w₂ / w₁ * x : ℝ) : Circ) + y
      fun_prop
  have e : g (v 1 - ((w₂ / w₁ * x : ℝ) : Circ)) = v := by
    rw [hg]; funext i
    fin_cases i
    · rfl
    · show ((w₂ / w₁ * x : ℝ) : Circ) + (v 1 - ((w₂ / w₁ * x : ℝ) : Circ)) = v 1
      abel
  rw [← e]
  have h3 : g (v 1 - ((w₂ / w₁ * x : ℝ) : Circ)) ∈ closure (g '' range fun k : ℤ => k • ((2 * π * (w₂ / w₁) : ℝ) : Circ)) :=
    image_closure_subset_closure_image cg (mem_image_of_mem g (hd _))
  refine closure_mono ?_ h3
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  refine ⟨(x + k * (2 * π)) / w₁, ?_⟩
  rw [hg]
  funext i
  fin_cases i
  · show ((w₁ * ((x + k * (2 * π)) / w₁) : ℝ) : Circ) = v 0
    rw [mul_div_cancel₀ _ hw1, AddCircle.coe_add, (coe_zero_iff (k * (2 * π))).2 ⟨k, rfl⟩, add_zero]
    exact hx
  · show ((w₂ * ((x + k * (2 * π)) / w₁) : ℝ) : Circ) = ((w₂ / w₁ * x : ℝ) : Circ) + k • ((2 * π * (w₂ / w₁) : ℝ) : Circ)
    rw [← AddCircle.coe_zsmul, ← AddCircle.coe_add, zsmul_eq_mul]
    congr 1
    field_simp

/-- **It always nearly returns**, in every dimension: at times later than any given one the spiral is as near as one likes to its start. -/
theorem returns (Ω : Fin n → ℝ) {U : Set (Fin n → Circ)} (hU : U ∈ 𝓝 0) (T : ℕ) : ∃ t : ℝ, (T : ℝ) ≤ t ∧ spiral Ω t ∈ U := by
  obtain ⟨a, -, m, hm, ha⟩ := (isCompact_univ (X := Fin n → Circ)).tendsto_subseq (x := fun k : ℕ => spiral Ω k) fun _ => mem_univ _
  have h : Tendsto (fun p : ℕ × ℕ => spiral Ω (m p.1) - spiral Ω (m p.2)) (atTop ×ˢ atTop) (𝓝 (a - a)) :=
    (ha.comp tendsto_fst).sub (ha.comp tendsto_snd)
  rw [sub_self, prod_atTop_atTop_eq] at h
  obtain ⟨⟨N, M⟩, hN⟩ := eventually_atTop.1 (h.eventually hU)
  have h1 := hN (m M + T + N, M) ⟨by simp only; omega, le_rfl⟩
  refine ⟨(m (m M + T + N) : ℝ) - m M, ?_, by rw [spiral_sub]; exact h1⟩
  have h2 : m M + T + N ≤ m (m M + T + N) := hm.le_apply
  have h3 : ((m M + T + N : ℕ) : ℝ) ≤ m (m M + T + N) := by exact_mod_cast h2
  push_cast at h3
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

/-! ## 4. The same at every scale -/

/-- The automorphism `(x, y) ↦ (y, x + y)` of the torus: Fibonacci's matrix. -/
def cat (v : Fin 2 → Circ) : Fin 2 → Circ := ![v 1, v 0 + v 1]

theorem cat_bijective : Function.Bijective cat := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun v => ![v 1 - v 0, v 0], fun v => ?_, fun v => ?_⟩ <;> funext i <;>
    fin_cases i <;> simp [cat]

/-- **Time made `φ` times longer is an automorphism of the torus.** -/
theorem golden_inflation (w t : ℝ) : spiral ![w, φ * w] (φ * t) = cat (spiral ![w, φ * w] t) := by
  funext i
  fin_cases i
  · show ((w * (φ * t) : ℝ) : Circ) = ((φ * w * t : ℝ) : Circ)
    congr 1; ring
  · show ((φ * w * (φ * t) : ℝ) : Circ) = ((w * t : ℝ) : Circ) + ((φ * w * t : ℝ) : Circ)
    rw [← AddCircle.coe_add]
    congr 1
    linear_combination (w * t) * goldenRatio_sq

/-- **The spiral looks the same at every scale `φⁿ`.** -/
theorem golden_every_scale (w t : ℝ) (n : ℕ) : spiral ![w, φ * w] (φ ^ n * t) = cat^[n] (spiral ![w, φ * w] t) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, golden_inflation, ih, Function.iterate_succ_apply']

/-- **It nearly returns at the Fibonacci numbers**: after `Fₙ` turns of the first plane the second misses by `2π ψⁿ`, `ψ = −1/φ`. -/
theorem golden_almost_period {w : ℝ} (hw : w ≠ 0) (n : ℕ) :
    spiral ![w, φ * w] (2 * π * Nat.fib n / w) = ![0, ((-(2 * π * ψ ^ n) : ℝ) : Circ)] := by
  have h := fib_succ_sub_goldenRatio_mul_fib n
  funext i
  fin_cases i
  · refine (coe_zero_iff _).2 ⟨Nat.fib n, ?_⟩
    show w * (2 * π * Nat.fib n / w) = _
    push_cast
    field_simp
  · show ((φ * w * (2 * π * Nat.fib n / w) : ℝ) : Circ) = ((-(2 * π * ψ ^ n) : ℝ) : Circ)
    have e : φ * w * (2 * π * Nat.fib n / w) = -(2 * π * ψ ^ n) + (Nat.fib (n + 1) : ℤ) * (2 * π) := by
      rw [← h]
      push_cast
      field_simp
      ring
    rw [e, AddCircle.coe_add, (coe_zero_iff ((Nat.fib (n + 1) : ℤ) * (2 * π))).2 ⟨_, rfl⟩, add_zero]

/-! ## 5. Two holes -/

/-- **A golden hole.** A Myers–Perry hole in six dimensions, with outer horizon `r = 1`, that stands still under the Ricci flow, whose clock stops on the horizon, and whose
spiral never closes, fills the torus, and is the same at every scale `φⁿ`. -/
theorem golden_hole : ∃ (μ w : ℝ) (a : Fin 2 → ℝ), 0 < μ ∧ 0 < w ∧ horizonFn μ a 1 = 0 ∧ (∀ r, 1 < r → 0 < horizonFn μ a r) ∧
    mpOm a 1 = ![w, φ * w] ∧ (∀ c, IsRicciFlow (fun _ => mpMetric μ a c) univ (mpDomain μ a c)) ∧
    (∀ (c : SphereChart 2) (p : Coord (2 + (2 + 2))), lat p ∈ c.W → p (iR 2) = 1 → quad (mpMetric μ a c) p (orbit 1 (mpOm a 1)) = 0) ∧
    (∀ t, spiral (mpOm a 1) t = 0 → t = 0) ∧ DenseRange (spiral (mpOm a 1)) ∧
    ∀ (n : ℕ) (t : ℝ), spiral (mpOm a 1) (φ ^ n * t) = cat^[n] (spiral (mpOm a 1) t) := by
  obtain ⟨μ, κ, a, hμ, hκ, h1, h2, h3⟩ := every_spiral_occurs two_pos ![1, φ]
  have e : mpOm a 1 = ![κ, φ * κ] := by
    rw [h3]; funext i
    fin_cases i
    · show κ * 1 = κ; ring
    · show κ * φ = φ * κ; ring
  have hi : Irrational (κ / (φ * κ)) := by
    have : κ / (φ * κ) = φ⁻¹ := by field_simp
    rw [this]; exact goldenRatio_irrational.inv
  refine ⟨μ, κ, a, hμ, hκ, h1, h2, e, fun c => stands_still μ a c, fun c p hp hpr => clock_stops one_ne_zero h1 c hp hpr, ?_, ?_, ?_⟩ <;> rw [e]
  · exact fun t ht => never_closes hi ht
  · exact fills hi
  · exact fun n t => golden_every_scale κ t n

/-- **A hole that turns at the logarithms of the primes.** For any `n ≥ 2` different primes there is a Myers–Perry hole in `2n + 2` dimensions, with outer horizon `r = 1`, whose
rates are `κ log pᵢ`; its spiral never closes. -/
theorem prime_hole (p : Fin n → Nat.Primes) (hp : Function.Injective p) (hn : 2 ≤ n) : ∃ (μ κ : ℝ) (a : Fin n → ℝ), 0 < μ ∧ 0 < κ ∧
    horizonFn μ a 1 = 0 ∧ (∀ r, 1 < r → 0 < horizonFn μ a r) ∧ (mpOm a 1 = fun i => κ * Real.log (p i : ℕ)) ∧
    ∀ t, spiral (mpOm a 1) t = 0 → t = 0 := by
  obtain ⟨μ, κ, a, hμ, hκ, h1, h2, h3⟩ := every_spiral_occurs (by omega : 0 < n) fun i => Real.log (p i : ℕ)
  refine ⟨μ, κ, a, hμ, hκ, h1, h2, h3, fun t ht => ?_⟩
  rw [h3] at ht
  obtain ⟨i, hi⟩ : ∃ i : Fin n, i = ⟨0, by omega⟩ := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j = ⟨1, by omega⟩ := ⟨_, rfl⟩
  have hij : p i ≠ p j := fun h => by have := hp h; rw [hi, hj, Fin.mk.injEq] at this; omega
  obtain ⟨k, hk⟩ := (coe_zero_iff _).1 (congrFun ht i)
  obtain ⟨l, hl⟩ := (coe_zero_iff _).1 (congrFun ht j)
  have hpi := Real.pi_ne_zero
  by_contra h0
  -- `l log pᵢ = k log pⱼ`
  have rel : (l : ℝ) * Real.log (p i : ℕ) - k * Real.log (p j : ℕ) = 0 := by
    have e1 : κ * t * (2 * π) * ((l : ℝ) * Real.log (p i : ℕ) - k * Real.log (p j : ℕ)) = 0 := by
      linear_combination (2 * π * l) * hk - (2 * π * k) * hl
    exact (mul_eq_zero.1 e1).resolve_left (mul_ne_zero (mul_ne_zero hκ.ne' h0) (mul_ne_zero two_ne_zero hpi))
  have hinj : Function.Injective ![p i, p j] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all
  have hli := RH.PhaseIndependence.log_primes_linearIndependent.comp ![p i, p j] hinj
  have h5 := LinearIndependent.pair_iff.1 (by
    convert hli using 1
    funext x
    fin_cases x <;> rfl : LinearIndependent ℚ ![Real.log ((p i : ℕ) : ℝ), Real.log ((p j : ℕ) : ℝ)]) l (-k) (by
      simp only [Rat.smul_def]
      push_cast
      linear_combination rel)
  have hl0 : (l : ℝ) = 0 := by exact_mod_cast h5.1
  rw [hl0, zero_mul] at hl
  have hlog : 0 < Real.log ((p j : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (p j).2.one_lt)
  have := mul_eq_zero.1 hl
  rcases this with h6 | h6
  · exact (mul_pos hκ hlog).ne' h6
  · exact h0 h6

end RH.HoleQuasicrystal

#print axioms RH.HoleQuasicrystal.stands_still
#print axioms RH.HoleQuasicrystal.clock_stops
#print axioms RH.HoleQuasicrystal.every_spiral_occurs
#print axioms RH.HoleQuasicrystal.closes
#print axioms RH.HoleQuasicrystal.never_closes
#print axioms RH.HoleQuasicrystal.fills
#print axioms RH.HoleQuasicrystal.returns
#print axioms RH.HoleQuasicrystal.golden_every_scale
#print axioms RH.HoleQuasicrystal.golden_almost_period
#print axioms RH.HoleQuasicrystal.golden_hole
#print axioms RH.HoleQuasicrystal.prime_hole
