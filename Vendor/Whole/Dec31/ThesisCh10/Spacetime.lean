import Mathlib
import Vendor.Whole.Dec31.ThesisCh10.Continuum
import Vendor.Whole.Dec30.ThesisDirac.WayPhases
import Vendor.Whole.Dec26.DiracTwistor.Maxwell
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 10's lattice Lagrangian in four dimensions: the face-centred lattice is space, the 24 ways are spacetime

Thesis chapter 10 (September text, `new-physics@df9e46f0c`), §10.1.3a, §10.3, §10.4; work list
`dag/plans/2027-01-01_thesis_ch10_lean_todo.md`, items 34, 102–103, 129. Tom, 2027-01-01: "we have that", "you're not
reading and connecting", "and maxwells".

**What the tree had, on one lattice.** ThesisDirac's four-dimensional lattice, the 24 ways `±e_μ ± e_ν` with the first
coordinate time (`RH.ThesisDirac.ways`), carries:
* Dirac's operator with Wilson's term and the network's own Wilson term at every site (`RH.ThesisDirac.oneWilson`), with
  one massless wave in four dimensions (`only_light`) and the Ihara pencil at rest (`rest_is_zeta`, `zeta_167`);
* **Maxwell's energy**: the squares of the flux of a field `F` through the 192 corners of a site add up to `12 Σ F_μν²`
  (`RH.ThesisDirac.triangles_are_maxwell`), and the massless field of spin one obeys Maxwell's equations
  `div F = 0`, `∂_t F = i curl F` (`RH.DiracTwistor.maxwell_iff`);
* Einstein's tensor from the loads of the ways (`WaysEinstein`, `quad_sum`) and `Σ_v (k·v)² = 12|k|²` (`ways_two`).

**What this file adds, and joins.**
* **`fcc_is_space`**: the ways with no step in time are exactly the 12 neighbours of the face-centred lattice of
  `Continuum` (`RH.ThesisCh10.Continuum.nb`). Chapter 10's spatial lattice is the time slice of the spacetime lattice.
* **`ways_four`**: `Σ_v (k·v)⁴ = 12|k|⁴` *exactly*, for every `k`: the 24 ways are a spherical 4-design, where the 12
  FCC neighbours are not (`Σ = 8Σkᵢ⁴ + 24Σkᵢ²kⱼ²`).
* **`symbol4_rate`**: the scalar symbol `σ_a(k) = (1/6a²) Σ_v (1 − cos(a k·v))` has `0 ≤ |k|² − σ_a(k) ≤ a²|k|⁴/12`;
  `symbol4_limit`. **`cubic4_rate`**, **`cubic4_limit`**: the cubic vertex of §10.1.3a tends to the Gram numerator
  `2(|p|²|q|² − (p·q)²)` in four dimensions, with the `O(a²)` constant.
* **`lattice_lagrangian`**: the three pieces on the same 24 ways at once: the scalar's kinetic symbol and its cubic vertex
  with their limits, and Maxwell's energy from the triangles.

**What it teaches.** The lattice artifact of the kinetic term is `a²Σ_v(k·v)⁴/(144)` to leading order. On the 24 ways
that is `a²|k|⁴/12`: a function of `|k|²` alone, so the first correction to the continuum is itself rotation invariant in
four dimensions. On the 12 FCC neighbours it is not. Adding time to the face-centred lattice the way chapter 10 does,
by the same rule `±e_μ ± e_ν`, is what makes the rotations exact one order further. Maxwell's energy on the same ways is
`12 Σ F²` for the same reason (`triangles_are_maxwell`, a 4-design sum over corners).

**What is not here.** The signature: the ways are Euclidean, time is the first coordinate by a Wick rotation, and the
Lorentzian continuation is not proved. The quartic vertex. The passage from `B₂(167)` at every site to a manifold
(ThesisDirac puts the network at each site; it is not the lattice).
-/

namespace RH.ThesisCh10.Spacetime

open Real Finset Matrix Filter Topology
open RH.ThesisCh10.Continuum (cubicA cubicA_lipschitz one_sub_cos_bounds)

/-! ## 1. Space is the time slice -/

/-- The 12 FCC neighbours over `ℤ`. -/
def nbZ : Fin 12 → Fin 3 → ℤ :=
  ![![1, 1, 0], ![1, -1, 0], ![-1, 1, 0], ![-1, -1, 0], ![1, 0, 1], ![1, 0, -1], ![-1, 0, 1], ![-1, 0, -1],
    ![0, 1, 1], ![0, 1, -1], ![0, -1, 1], ![0, -1, -1]]

theorem nb_cast (i : Fin 12) (j : Fin 3) : RH.ThesisCh10.Continuum.nb i j = (nbZ i j : ℝ) := by
  fin_cases i <;> fin_cases j <;> simp [RH.ThesisCh10.Continuum.nb, nbZ]

/-- **The face-centred lattice is space** (item 102): the ways with no step in time are the 12 FCC neighbours. -/
theorem fcc_is_space :
    RH.ThesisDirac.ways.filter (fun v => v 0 = 0) = Finset.univ.image (fun i : Fin 12 => ![0, nbZ i 0, nbZ i 1, nbZ i 2]) := by
  decide +kernel

/-! ## 2. The 24 ways are a 4-design -/

/-- `k·v` on the spacetime lattice. -/
def d4 (k : Fin 4 → ℝ) (v : Fin 4 → ℤ) : ℝ := ∑ μ, k μ * v μ

/-- `|k|²`. -/
def nsq4 (k : Fin 4 → ℝ) : ℝ := k ⬝ᵥ k

theorem nsq4_nonneg (k : Fin 4 → ℝ) : 0 ≤ nsq4 k := by
  simp only [nsq4, dotProduct, Fin.sum_univ_four]
  nlinarith [mul_self_nonneg (k 0), mul_self_nonneg (k 1), mul_self_nonneg (k 2), mul_self_nonneg (k 3)]

/-- `Σ_v (k·v)² = 12|k|²` (the tree's `RH.ThesisDirac.ways_two`, here over `ℝ`). -/
theorem ways_two (k : Fin 4 → ℝ) : ∑ v ∈ RH.ThesisDirac.ways, d4 k v ^ 2 = 12 * nsq4 k := by
  rw [RH.ThesisDirac.ways_sum]; simp [d4, nsq4, dotProduct, Fin.sum_univ_four]; ring

/-- **`Σ_v (k·v)⁴ = 12|k|⁴` exactly**: the 24 ways are a spherical 4-design. -/
theorem ways_four (k : Fin 4 → ℝ) : ∑ v ∈ RH.ThesisDirac.ways, d4 k v ^ 4 = 12 * nsq4 k ^ 2 := by
  rw [RH.ThesisDirac.ways_sum]; simp [d4, nsq4, dotProduct, Fin.sum_univ_four]; ring

/-- The 12 FCC neighbours are not: `Σ_v (k·v)⁴` is not a function of `|k|²`. -/
theorem fcc_quartic (k : Fin 3 → ℝ) :
    ∑ v, (k ⬝ᵥ RH.ThesisCh10.Continuum.nb v) ^ 4 =
      8 * (k 0 ^ 4 + k 1 ^ 4 + k 2 ^ 4) + 24 * (k 0 ^ 2 * k 1 ^ 2 + k 0 ^ 2 * k 2 ^ 2 + k 1 ^ 2 * k 2 ^ 2) := by
  simp only [RH.ThesisCh10.Continuum.nb, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.sum_univ_three]
  simp
  ring

/-- The 12 FCC neighbours are not a 4-design: along an axis the unit vector gives 8, along a face diagonal 10. -/
theorem fcc_not_design :
    ∑ v, (![1, 0, 0] ⬝ᵥ RH.ThesisCh10.Continuum.nb v) ^ 4 = 8 ∧
      (∑ v, ((![1, 1, 0] : Fin 3 → ℝ) ⬝ᵥ RH.ThesisCh10.Continuum.nb v) ^ 4) / 4 = 10 := by
  rw [fcc_quartic, fcc_quartic]; simp; norm_num

/-! ## 3. The scalar on spacetime -/

/-- The normalised symbol of the Laplacian on the 24 ways at spacing `a`. -/
noncomputable def sym4 (a : ℝ) (k : Fin 4 → ℝ) : ℝ := (1 / (6 * a ^ 2)) * ∑ v ∈ RH.ThesisDirac.ways, (1 - Real.cos (a * d4 k v))

/-- **The symbol is `|k|²` with an isotropic `O(a²)` artifact**: `0 ≤ |k|² − σ_a(k) ≤ a²|k|⁴/12`. -/
theorem symbol4_rate {a : ℝ} (ha : a ≠ 0) (k : Fin 4 → ℝ) :
    0 ≤ nsq4 k - sym4 a k ∧ nsq4 k - sym4 a k ≤ a ^ 2 * nsq4 k ^ 2 / 12 := by
  have ha2 : 0 < a ^ 2 := by positivity
  set S := ∑ v ∈ RH.ThesisDirac.ways, (1 - Real.cos (a * d4 k v)) with hS
  have hup : S ≤ 6 * a ^ 2 * nsq4 k := by
    calc S ≤ ∑ v ∈ RH.ThesisDirac.ways, (a * d4 k v) ^ 2 / 2 := Finset.sum_le_sum fun v _ => (one_sub_cos_bounds _).2
      _ = a ^ 2 / 2 * ∑ v ∈ RH.ThesisDirac.ways, d4 k v ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      _ = 6 * a ^ 2 * nsq4 k := by rw [ways_two]; ring
  have hlo : 6 * a ^ 2 * nsq4 k - a ^ 4 * nsq4 k ^ 2 / 2 ≤ S := by
    calc 6 * a ^ 2 * nsq4 k - a ^ 4 * nsq4 k ^ 2 / 2
        = a ^ 2 / 2 * ∑ v ∈ RH.ThesisDirac.ways, d4 k v ^ 2 - a ^ 4 / 24 * ∑ v ∈ RH.ThesisDirac.ways, d4 k v ^ 4 := by
          rw [ways_two, ways_four]; ring
      _ = ∑ v ∈ RH.ThesisDirac.ways, ((a * d4 k v) ^ 2 / 2 - (a * d4 k v) ^ 4 / 24) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ S := Finset.sum_le_sum fun v _ => (one_sub_cos_bounds _).1
  have hsym : sym4 a k = S / (6 * a ^ 2) := by rw [sym4, ← hS]; field_simp
  rw [hsym]
  constructor
  · rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith [hlo]

theorem sym4_nonneg (a : ℝ) (k : Fin 4 → ℝ) : 0 ≤ sym4 a k := by
  unfold sym4
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => by linarith [Real.cos_le_one (a * d4 k v)])

/-- **`σ_a(k) → |k|²`.** -/
theorem symbol4_limit (k : Fin 4 → ℝ) : Tendsto (fun a => sym4 a k) (𝓝[≠] 0) (𝓝 (nsq4 k)) := by
  have hb : Tendsto (fun a : ℝ => a ^ 2 * nsq4 k ^ 2 / 12) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun a : ℝ => a ^ 2 * nsq4 k ^ 2 / 12) (𝓝 0) (𝓝 (0 ^ 2 * nsq4 k ^ 2 / 12)) :=
      ((continuous_pow 2).mul continuous_const).div_const 12 |>.tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun a => nsq4 k - sym4 a k) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with a ha using (symbol4_rate ha k).1
    · filter_upwards [self_mem_nhdsWithin] with a ha using (symbol4_rate ha k).2
  simpa using (tendsto_const_nhds (x := nsq4 k)).sub hd

/-- **The cubic vertex on spacetime with its `O(a²)` artifact.** -/
theorem cubic4_rate {a : ℝ} (ha : a ≠ 0) (p q : Fin 4 → ℝ) :
    |cubicA (sym4 a p) (sym4 a q) (sym4 a (p + q)) - 2 * (nsq4 p * nsq4 q - (p ⬝ᵥ q) ^ 2)| ≤
      9 * (nsq4 p + nsq4 q + nsq4 (p + q)) * (a ^ 2 * (nsq4 p ^ 2 + nsq4 q ^ 2 + nsq4 (p + q) ^ 2) / 12) := by
  have hg : 2 * (nsq4 p * nsq4 q - (p ⬝ᵥ q) ^ 2) = cubicA (nsq4 p) (nsq4 q) (nsq4 (p + q)) := by
    simp only [cubicA, nsq4]; rw [RH.ThesisCh10.Action.gram_numerator]
  rw [hg]
  have n1 := nsq4_nonneg p; have n2 := nsq4_nonneg q; have n3 := nsq4_nonneg (p + q)
  have r1 := symbol4_rate ha p; have r2 := symbol4_rate ha q; have r3 := symbol4_rate ha (p + q)
  have s1 := sym4_nonneg a p; have s2 := sym4_nonneg a q; have s3 := sym4_nonneg a (p + q)
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  set ε := a ^ 2 * (nsq4 p ^ 2 + nsq4 q ^ 2 + nsq4 (p + q) ^ 2) / 12
  have e1 : a ^ 2 * nsq4 p ^ 2 / 12 ≤ ε := by
    simp only [ε]; nlinarith [mul_nonneg ha2 (sq_nonneg (nsq4 q)), mul_nonneg ha2 (sq_nonneg (nsq4 (p + q)))]
  have e2 : a ^ 2 * nsq4 q ^ 2 / 12 ≤ ε := by
    simp only [ε]; nlinarith [mul_nonneg ha2 (sq_nonneg (nsq4 p)), mul_nonneg ha2 (sq_nonneg (nsq4 (p + q)))]
  have e3 : a ^ 2 * nsq4 (p + q) ^ 2 / 12 ≤ ε := by
    simp only [ε]; nlinarith [mul_nonneg ha2 (sq_nonneg (nsq4 p)), mul_nonneg ha2 (sq_nonneg (nsq4 q))]
  refine cubicA_lipschitz (by positivity)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    ?_ ?_ ?_
  · rw [abs_sub_comm, abs_le]; constructor <;> linarith [r1.1, r1.2]
  · rw [abs_sub_comm, abs_le]; constructor <;> linarith [r2.1, r2.2]
  · rw [abs_sub_comm, abs_le]; constructor <;> linarith [r3.1, r3.2]

/-- **The cubic vertex on spacetime tends to the Gram numerator.** -/
theorem cubic4_limit (p q : Fin 4 → ℝ) :
    Tendsto (fun a => cubicA (sym4 a p) (sym4 a q) (sym4 a (p + q))) (𝓝[≠] 0)
      (𝓝 (2 * (nsq4 p * nsq4 q - (p ⬝ᵥ q) ^ 2))) := by
  have hg : 2 * (nsq4 p * nsq4 q - (p ⬝ᵥ q) ^ 2) = cubicA (nsq4 p) (nsq4 q) (nsq4 (p + q)) := by
    simp only [cubicA, nsq4]; rw [RH.ThesisCh10.Action.gram_numerator]
  rw [hg]
  have h1 := symbol4_limit p; have h2 := symbol4_limit q; have h3 := symbol4_limit (p + q)
  simp only [cubicA]
  exact ((((h1.mul h2).add (h1.mul h3)).add (h2.mul h3)).sub
    (((h1.pow 2).add (h2.pow 2)).add (h3.pow 2) |>.const_mul (1 / 2)))

/-! ## 4. The lattice Lagrangian on the 24 ways -/

/-- **Chapter 10's lattice Lagrangian on one spacetime lattice**: on the 24 ways, whose time slice is the face-centred
lattice, the scalar's kinetic symbol is `|k|²` up to `a²|k|⁴/12` and tends to it; its cubic vertex tends to the Gram
numerator; and the squares of a field's flux through the 192 corners are Maxwell's energy `12 Σ F_μν²`. -/
theorem lattice_lagrangian (F : Matrix (Fin 4) (Fin 4) ℝ) (p q : Fin 4 → ℝ) :
    RH.ThesisDirac.ways.filter (fun v => v 0 = 0) = Finset.univ.image (fun i : Fin 12 => ![0, nbZ i 0, nbZ i 1, nbZ i 2]) ∧
      (∀ a ≠ 0, ∀ k, 0 ≤ nsq4 k - sym4 a k ∧ nsq4 k - sym4 a k ≤ a ^ 2 * nsq4 k ^ 2 / 12) ∧
      Tendsto (fun a => sym4 a p) (𝓝[≠] 0) (𝓝 (nsq4 p)) ∧
      Tendsto (fun a => cubicA (sym4 a p) (sym4 a q) (sym4 a (p + q))) (𝓝[≠] 0)
        (𝓝 (2 * (nsq4 p * nsq4 q - (p ⬝ᵥ q) ^ 2))) ∧
      ∑ c ∈ RH.ThesisDirac.corners, ((∑ μ, ∑ ν, F μ ν * ((c.1 μ : ℝ) * c.2 ν)) / 2) ^ 2 = 12 * ∑ μ, ∑ ν, F μ ν ^ 2 :=
  ⟨fcc_is_space, fun _ ha k => symbol4_rate ha k, symbol4_limit p, cubic4_limit p q,
    RH.ThesisDirac.triangles_are_maxwell F⟩

end RH.ThesisCh10.Spacetime
