import Mathlib
import Vendor.Whole.Dec31.ThesisCh10.Action
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 10 §10.1.3a: the continuum limit of the scalar square on the face-centred cubic lattice

Thesis chapter 10 (September text, `new-physics@df9e46f0c`), §10.1.3a; work list
`dag/plans/2027-01-01_thesis_ch10_lean_todo.md`, item 34 (now built) and items 102–103 (the kinetic term, joined).

**The chapter's statement.** "On the separate periodic spatial FCC construction, the normalized symbol tends to `p²` and
the cubic factor tends to this Gram numerator with `O(a²)` artifacts at fixed smooth fields and physical momenta."

**What is proved.** The FCC Laplacian at spacing `a`, with its 12 neighbours `v = (±1, ±1, 0)` and permutations, has the
normalised symbol `σ_a(k) = (1/4a²) Σ_v (1 − cos(a k·v))` (`sym`).
* **`symbol_rate`**: `0 ≤ |k|² − σ_a(k) ≤ a²|k|⁴/8` for every `a ≠ 0` and every `k`: the symbol is `|k|²` with an `O(a²)`
  artifact, uniform in direction. It rests on `Σ_v (k·v)² = 8|k|²` (`tight`, the tree's `RH.ThesisDirac.tight` on the
  same 12 vectors), `Σ_v (k·v)⁴ ≤ 12|k|⁴` (`quartic`, exactly `8Σkᵢ⁴ + 24Σ_{i<j}kᵢ²kⱼ²`), and
  `x²/2 − x⁴/24 ≤ 1 − cos x ≤ x²/2` (`one_sub_cos_bounds`).
* **`symbol_limit`**: `σ_a(k) → |k|²` as `a → 0`.
* **`cubic_rate`**: the cubic factor `A(σ_a(p), σ_a(q), σ_a(p + q))` of §10.1.3a differs from the Gram numerator
  `2(|p|²|q|² − (p·q)²)` by at most `9Rε`, `R = |p|² + |q|² + |p + q|²`, `ε = a²(|p|⁴ + |q|⁴ + |p + q|⁴)/8`: the chapter's
  `O(a²)` artifact, with the constant. **`cubic_limit`**: it tends to the Gram numerator.

**With the kinetic term.** The tree's `RH.ThesisDirac.hop_is_dirac`, `light_cone`, `zeros_of_hop`, `one_massless_wave`
give the same lattice's Dirac operator and its light cone; here is its scalar part with the interaction vertex. The Gram
numerator is what momentum conservation `p + q` makes of `A` (`RH.ThesisCh10.Action.gram_numerator`): on the Brandt graph
there is no such composition law, which is why the chapter goes to the FCC lattice for this limit.

**What it is not.** Space only, and Euclidean: no time direction, no causal prescription, no four-dimensional theory
(the chapter's own caveat). The `B₂(167)` graph is not this lattice.
-/

namespace RH.ThesisCh10.Continuum

open Real Finset Matrix Filter Topology

/-- The 12 nearest neighbours of the face-centred cubic lattice. -/
def nb : Fin 12 → Fin 3 → ℝ :=
  ![![1, 1, 0], ![1, -1, 0], ![-1, 1, 0], ![-1, -1, 0], ![1, 0, 1], ![1, 0, -1], ![-1, 0, 1], ![-1, 0, -1],
    ![0, 1, 1], ![0, 1, -1], ![0, -1, 1], ![0, -1, -1]]

/-- `|k|²`. -/
def nsq (k : Fin 3 → ℝ) : ℝ := k ⬝ᵥ k

/-- The normalised symbol of the FCC Laplacian at spacing `a`. -/
noncomputable def sym (a : ℝ) (k : Fin 3 → ℝ) : ℝ := (1 / (4 * a ^ 2)) * ∑ v, (1 - Real.cos (a * (k ⬝ᵥ nb v)))

/-- **`Σ_v (k·v)² = 8|k|²`** (the tree's `RH.ThesisDirac.tight`). -/
theorem tight (k : Fin 3 → ℝ) : ∑ v, (k ⬝ᵥ nb v) ^ 2 = 8 * nsq k := by
  simp only [nsq, nb, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.sum_univ_three]
  simp
  ring

/-- **`Σ_v (k·v)⁴ ≤ 12|k|⁴`**. -/
theorem quartic (k : Fin 3 → ℝ) : ∑ v, (k ⬝ᵥ nb v) ^ 4 ≤ 12 * nsq k ^ 2 := by
  simp only [nsq, nb, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.sum_univ_three]
  simp
  nlinarith [sq_nonneg (k 0 ^ 2), sq_nonneg (k 1 ^ 2), sq_nonneg (k 2 ^ 2)]

theorem nsq_nonneg (k : Fin 3 → ℝ) : 0 ≤ nsq k := by
  simp only [nsq, dotProduct, Fin.sum_univ_three]
  nlinarith [mul_self_nonneg (k 0), mul_self_nonneg (k 1), mul_self_nonneg (k 2)]

/-- **`x²/2 − x⁴/24 ≤ 1 − cos x ≤ x²/2`**. -/
theorem one_sub_cos_bounds (x : ℝ) : x ^ 2 / 2 - x ^ 4 / 24 ≤ 1 - Real.cos x ∧ 1 - Real.cos x ≤ x ^ 2 / 2 := by
  refine ⟨?_, by linarith [Real.one_sub_sq_div_two_le_cos (x := x)]⟩
  set y := x / 2 with hy
  have hx : x = 2 * y := by rw [hy]; ring
  have hc : Real.cos x = 1 - 2 * Real.sin y ^ 2 := by
    rw [hx, Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq y]
  have key : y ^ 2 - y ^ 4 / 3 ≤ Real.sin y ^ 2 := by
    by_cases h3 : y ^ 2 ≤ 3
    · have hb := Real.abs_sub_sin_le y
      have hs : |y| - |y| ^ 3 / 6 ≤ |Real.sin y| := by
        have := abs_sub_abs_le_abs_sub y (Real.sin y); linarith
      have hy0 : 0 ≤ |y| - |y| ^ 3 / 6 := by
        have h6 : |y| ^ 2 ≤ 3 := by rw [sq_abs]; exact h3
        nlinarith [abs_nonneg y]
      have := mul_le_mul hs hs hy0 (abs_nonneg _)
      rw [← sq_abs (Real.sin y)]
      have e : (|y| - |y| ^ 3 / 6) * (|y| - |y| ^ 3 / 6) = y ^ 2 - y ^ 4 / 3 + y ^ 6 / 36 := by
        have h2 : |y| ^ 2 = y ^ 2 := sq_abs y
        have h4 : |y| ^ 4 = y ^ 4 := by rw [show |y| ^ 4 = (|y| ^ 2) ^ 2 by ring, h2]; ring
        have h6 : |y| ^ 6 = y ^ 6 := by rw [show |y| ^ 6 = (|y| ^ 2) ^ 3 by ring, h2]; ring
        calc (|y| - |y| ^ 3 / 6) * (|y| - |y| ^ 3 / 6) = |y| ^ 2 - |y| ^ 4 / 3 + |y| ^ 6 / 36 := by ring
          _ = y ^ 2 - y ^ 4 / 3 + y ^ 6 / 36 := by rw [h2, h4, h6]
      nlinarith [sq_nonneg (y ^ 3)]
    · push Not at h3
      nlinarith [sq_nonneg (Real.sin y)]
  rw [hc, hx]; nlinarith [key]

/-- **The symbol is `|k|²` with an `O(a²)` artifact**: `0 ≤ |k|² − σ_a(k) ≤ a²|k|⁴/8`. -/
theorem symbol_rate {a : ℝ} (ha : a ≠ 0) (k : Fin 3 → ℝ) :
    0 ≤ nsq k - sym a k ∧ nsq k - sym a k ≤ a ^ 2 * nsq k ^ 2 / 8 := by
  have ha2 : 0 < a ^ 2 := by positivity
  set S := ∑ v, (1 - Real.cos (a * (k ⬝ᵥ nb v))) with hS
  have hup : S ≤ 4 * a ^ 2 * nsq k := by
    calc S ≤ ∑ v, (a * (k ⬝ᵥ nb v)) ^ 2 / 2 := Finset.sum_le_sum fun v _ => (one_sub_cos_bounds _).2
      _ = a ^ 2 / 2 * ∑ v, (k ⬝ᵥ nb v) ^ 2 := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
      _ = 4 * a ^ 2 * nsq k := by rw [tight]; ring
  have hlo : 4 * a ^ 2 * nsq k - a ^ 4 * nsq k ^ 2 / 2 ≤ S := by
    calc 4 * a ^ 2 * nsq k - a ^ 4 * nsq k ^ 2 / 2
        ≤ a ^ 2 / 2 * ∑ v, (k ⬝ᵥ nb v) ^ 2 - a ^ 4 / 24 * ∑ v, (k ⬝ᵥ nb v) ^ 4 := by
          rw [tight]; nlinarith [quartic k, pow_nonneg ha2.le 2]
      _ = ∑ v, ((a * (k ⬝ᵥ nb v)) ^ 2 / 2 - (a * (k ⬝ᵥ nb v)) ^ 4 / 24) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => by ring
      _ ≤ S := Finset.sum_le_sum fun v _ => (one_sub_cos_bounds _).1
  have hsym : sym a k = S / (4 * a ^ 2) := by rw [sym, ← hS]; field_simp
  rw [hsym]
  constructor
  · rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith [hlo]

/-- **`σ_a(k) → |k|²` as `a → 0`.** -/
theorem symbol_limit (k : Fin 3 → ℝ) : Tendsto (fun a => sym a k) (𝓝[≠] 0) (𝓝 (nsq k)) := by
  have hb : Tendsto (fun a : ℝ => a ^ 2 * nsq k ^ 2 / 8) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun a : ℝ => a ^ 2 * nsq k ^ 2 / 8) (𝓝 0) (𝓝 (0 ^ 2 * nsq k ^ 2 / 8)) := by
      exact ((continuous_pow 2).mul continuous_const).div_const 8 |>.tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun a => nsq k - sym a k) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with a ha using (symbol_rate ha k).1
    · filter_upwards [self_mem_nhdsWithin] with a ha using (symbol_rate ha k).2
  have := (tendsto_const_nhds (x := nsq k)).sub hd
  simpa using this

/-- The cubic factor of §10.1.3a: `A(x, y, z) = xy + xz + yz − ½(x² + y² + z²)`. -/
noncomputable def cubicA (x y z : ℝ) : ℝ := x * y + x * z + y * z - (1 / 2) * (x ^ 2 + y ^ 2 + z ^ 2)

/-- `A` is Lipschitz on bounded sets: `|A(x′, y′, z′) − A(x, y, z)| ≤ 9Rε`. -/
theorem cubicA_lipschitz {x y z x' y' z' R ε : ℝ} (hR : 0 ≤ R)
    (hx : |x| ≤ R) (hy : |y| ≤ R) (hz : |z| ≤ R) (hx' : |x'| ≤ R) (hy' : |y'| ≤ R) (hz' : |z'| ≤ R)
    (ex : |x' - x| ≤ ε) (ey : |y' - y| ≤ ε) (ez : |z' - z| ≤ ε) :
    |cubicA x' y' z' - cubicA x y z| ≤ 9 * R * ε := by
  have key : cubicA x' y' z' - cubicA x y z =
      x' * (y' - y) + y * (x' - x) + x' * (z' - z) + z * (x' - x) + y' * (z' - z) + z * (y' - y) -
        (1 / 2) * ((x' + x) * (x' - x) + (y' + y) * (y' - y) + (z' + z) * (z' - z)) := by
    simp only [cubicA]; ring
  have b : ∀ {u d : ℝ}, |u| ≤ R → |d| ≤ ε → -(R * ε) ≤ u * d ∧ u * d ≤ R * ε := fun hu hd =>
    abs_le.1 (by rw [abs_mul]; exact mul_le_mul hu hd (abs_nonneg _) hR)
  have b2 : ∀ {u v d : ℝ}, |u| ≤ R → |v| ≤ R → |d| ≤ ε →
      -(2 * R * ε) ≤ (u + v) * d ∧ (u + v) * d ≤ 2 * R * ε := fun hu hv hd => by
    have h1 := b hu hd; have h2 := b hv hd
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have t1 := b hx' ey; have t2 := b hy ex; have t3 := b hx' ez; have t4 := b hz ex
  have t5 := b hy' ez; have t6 := b hz ey
  have s1 := b2 hx' hx ex; have s2 := b2 hy' hy ey; have s3 := b2 hz' hz ez
  rw [key, abs_le]; constructor <;> nlinarith

/-- **The cubic factor with its `O(a²)` artifact**: `|A(σ_a(p), σ_a(q), σ_a(p + q)) − 2(|p|²|q|² − (p·q)²)| ≤ 9Rε`,
`R = |p|² + |q|² + |p + q|²`, `ε = a²(|p|⁴ + |q|⁴ + |p + q|⁴)/8`. -/
theorem cubic_rate {a : ℝ} (ha : a ≠ 0) (p q : Fin 3 → ℝ) :
    |cubicA (sym a p) (sym a q) (sym a (p + q)) - 2 * (nsq p * nsq q - (p ⬝ᵥ q) ^ 2)| ≤
      9 * (nsq p + nsq q + nsq (p + q)) * (a ^ 2 * (nsq p ^ 2 + nsq q ^ 2 + nsq (p + q) ^ 2) / 8) := by
  have hg : 2 * (nsq p * nsq q - (p ⬝ᵥ q) ^ 2) = cubicA (nsq p) (nsq q) (nsq (p + q)) := by
    simp only [cubicA, nsq]; rw [RH.ThesisCh10.Action.gram_numerator]
  rw [hg]
  have n1 := nsq_nonneg p; have n2 := nsq_nonneg q; have n3 := nsq_nonneg (p + q)
  have r1 := symbol_rate ha p; have r2 := symbol_rate ha q; have r3 := symbol_rate ha (p + q)
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  set R := nsq p + nsq q + nsq (p + q)
  set ε := a ^ 2 * (nsq p ^ 2 + nsq q ^ 2 + nsq (p + q) ^ 2) / 8
  have e1 : a ^ 2 * nsq p ^ 2 / 8 ≤ ε := by
    simp only [ε]; nlinarith [mul_nonneg ha2 (sq_nonneg (nsq q)), mul_nonneg ha2 (sq_nonneg (nsq (p + q)))]
  have e2 : a ^ 2 * nsq q ^ 2 / 8 ≤ ε := by
    simp only [ε]; nlinarith [mul_nonneg ha2 (sq_nonneg (nsq p)), mul_nonneg ha2 (sq_nonneg (nsq (p + q)))]
  have e3 : a ^ 2 * nsq (p + q) ^ 2 / 8 ≤ ε := by
    simp only [ε]; nlinarith [mul_nonneg ha2 (sq_nonneg (nsq p)), mul_nonneg ha2 (sq_nonneg (nsq q))]
  refine cubicA_lipschitz (by positivity)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    ?_ ?_ ?_ ?_ ?_ ?_
  · -- `|σ_a(p)| ≤ R`: `σ_a ≥ 0` since `1 − cos ≥ 0`
    have : 0 ≤ sym a p := by
      unfold sym; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => by linarith [Real.cos_le_one (a * (p ⬝ᵥ nb v))])
    rw [abs_le]; constructor <;> linarith [r1.1]
  · have : 0 ≤ sym a q := by
      unfold sym; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => by linarith [Real.cos_le_one (a * (q ⬝ᵥ nb v))])
    rw [abs_le]; constructor <;> linarith [r2.1]
  · have : 0 ≤ sym a (p + q) := by
      unfold sym
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => by linarith [Real.cos_le_one (a * ((p + q) ⬝ᵥ nb v))])
    rw [abs_le]; constructor <;> linarith [r3.1]
  · rw [abs_sub_comm, abs_le]; constructor <;> linarith [r1.1, r1.2]
  · rw [abs_sub_comm, abs_le]; constructor <;> linarith [r2.1, r2.2]
  · rw [abs_sub_comm, abs_le]; constructor <;> linarith [r3.1, r3.2]

/-- **The cubic factor tends to the Gram numerator** `2(|p|²|q|² − (p·q)²)` as `a → 0`. -/
theorem cubic_limit (p q : Fin 3 → ℝ) :
    Tendsto (fun a => cubicA (sym a p) (sym a q) (sym a (p + q))) (𝓝[≠] 0)
      (𝓝 (2 * (nsq p * nsq q - (p ⬝ᵥ q) ^ 2))) := by
  have hg : 2 * (nsq p * nsq q - (p ⬝ᵥ q) ^ 2) = cubicA (nsq p) (nsq q) (nsq (p + q)) := by
    simp only [cubicA, nsq]; rw [RH.ThesisCh10.Action.gram_numerator]
  rw [hg]
  have h1 := symbol_limit p; have h2 := symbol_limit q; have h3 := symbol_limit (p + q)
  simp only [cubicA]
  exact ((((h1.mul h2).add (h1.mul h3)).add (h2.mul h3)).sub
    (((h1.pow 2).add (h2.pow 2)).add (h3.pow 2) |>.const_mul (1 / 2)))

end RH.ThesisCh10.Continuum
