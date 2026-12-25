import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.CascadeCounts
import Vendor.Whole.Dec24.PlaneJoins.AE3Star
import Vendor.Whole.Dec24.PlaneJoins.ThetaPair
import Vendor.Whole.Dec24.GravityLaw.MyersPerryVacuum
import Vendor.Whole.Dec24.PenroseProcess.MyersPerryProcess
import Vendor.Dec12.MyersPerry
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.SpinCountsByDecide

/-!
# The cascade's spins and vertices, its second shells, and the origin document's numbers

Tom, 2026-12-24: "yea you have a list deploy an agent for each to serach everything in the tree"

`CascadeCounts` joined the thesis's ladder to the lattices and left its spin and vertex counts, `65520` and `2160` open. This
file closes them. The thesis's tables are `spinAt` and `vertexAt` of `YMClosure/SpinCountsByDecide.lean` (in the build): spins
3, 7, 11, 15 and vertices 4, 8, 12, 16 at ranks 8, 16, 24, 32.

**Spins and vertices.**
* `geom_boosts`, **`photonCount_boosts`**, **`photonCount_cosh`**: at every even rank `2m + 2` the number of isotropic lines
  mod `p`, which is the number of neighbours at `p`, is `pᵐ` times the sum of the traces of the boosts by `1, p, …, pᵐ`.
  `counts_in_tables`: `RH.PlaneJoins.e8_count` and `count_boosts` (ranks 8, 16, 24, 32) in the thesis's tables.
* **`boosts_that_move`**: of these `m + 1` boosts exactly `m` are sub-extremal holes; the last, at rapidity 0, is the extremal
  one, with its double horizon at `½`; the largest rapidity is `m log p`.
* **`spin_vertex_planes`**: `spinAt n` is the number of rotation planes in dimension `n`, `n/2 − 1`; `vertexAt n` is the number
  of rotation planes in dimension `n + 2`, `n/2`. So the vertex count is the spin count after the plane `U` is added.
* **`spin_vertex_boosts`**: `vertexAt n` is how many boosts the neighbour count at rank `n` has, `spinAt n` how many of them are
  sub-extremal, and `spinAt n · log p` the largest rapidity.
* **`spin_vertex_myersPerry`**: with `spinAt n` spins the Myers–Perry metric has dimension `n`, with `vertexAt n` spins
  dimension `n + 2`; both solve Einstein's vacuum equations (`RH.GravityLaw.MyersPerryVacuum.mpMetric_isVacuum`).
* **`spin_vertex_half`**, `vertex_extremal_half`: `spinAxis n` is the spin count plus `½` and the vertex count less `½`; the
  thesis's `S/(d − 2)` is `½` in every even dimension above 2; at the extremal spin the planes' shares of the mass add to `½`.

**`2160` and `4320`.**
* **`e8_second_shell`**: 2160 vectors of norm 4 in `E8`. `one_copy_shell_ncard`, **`bw16_eq_two_e8_shells`**: the 4320 minimal
  vectors of the Barnes–Wall lattice are as many as the vectors of that norm of `E8 ⊕ E8` inside one of its two copies.
* **`second_shell_frame`**, **`second_shell_classes`**, `shells_by_neighbours`: the 2160 fall 16 to a class mod `2 E8`, in 135
  classes, and 135 is the number of 2-neighbours of `E8`. So `2160 = 16 · 135` and `4320 = 32 · 135`.

**`65520`.**
* **`leech_65520`**: `196560 = 3 · 65520`, and the 3 is `(1 + 2¹¹ − τ(2))/691`.
* **`leech_65520_average`**: `65520/691` is the average number of roots over the 24 classes; measured from it, the root counts 0
  and 48 of the two lattices of the step give the Leech row of the 2-neighbour operator, whose `98280` is half of 196560.

**The origin document** (`docs/DERIVATION_CHAIN_CLEAN.md`, January 2026), read from start to end, its numbers that are counts here:
* **`origin_kissing_table`** (lines 3973–3979, 3981, 4859): its kissing numbers 2, 6, 12, 24, 240 in dimensions 1, 2, 3, 4, 8, and
  `12² = 2 · 6 · 12 = F₁₂`.
* **`origin_twelve`** (lines 5151–5154, 5256, 23870–23873, 25574): the 12 neighbours of a site as `1 + 4 + 7`, as three planes of
  4, as `4 + 4 + 4` by height, as `3 + 6 + 3` by layer; 48 contacts.
* **`origin_shells`** (lines 3982, 4676, 4681): `1 + 12 + 42 = 55` and `147 = 144 + 3`, as sites of the cuboctahedra of size 2 and 3.
* **`origin_three`** (line 10324): `F₄ = φ² + 1/φ²`, the trace of the golden step of the fold.
It has no 480, 2160, 4320, 65520, 196560, no spin or vertex count and no `E8`, `D₄` or Leech by name; those come with the thesis.

Why it is here: the thesis's cascade has one rule at every rung. The rank `n`, the spins `n/2 − 1` and the vertices `n/2` are
the exponent, the number of moving boosts and the number of boosts of one neighbour step, and they are the planes of a vacuum
hole before and after the plane `U` is added.

Not here: a map from the vacuum hole to the neighbour step; the two are joined by the number of planes. A bijection between the
minimal vectors of the Barnes–Wall lattice and the two shells of `E8`; the two sets are shown to have the same size.
-/

set_option autoImplicit false

namespace RH.PlaneJoins

open Matrix Finset RH.D16Rung RH.AbsoluteShtuka RH.OpenAIERH.Tensor RH.CodeLadder RH.CodeDescent
open RH.GluedGenus (rotationPlanes)

/- The grh-compact port makes `Classical.decEq` an instance; keep the computable ones. -/
attribute [local instance 10000] instDecidableEqFin Matrix.decidableEq ZMod.decidableEq Fintype.decidablePiFintype
  Int.instDecidableEq instDecidableEqProd

/-! ## 1. The neighbour count at every even rank is a sum of boosts -/

theorem geom_boosts {x : ℝ} (hx : x ≠ 0) (m : ℕ) :
    ∑ j ∈ range (2 * m + 1), x ^ j + x ^ m = x ^ m * ∑ j ∈ range (m + 1), (x ^ j + (x ^ j)⁻¹) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hL : ∑ j ∈ range (2 * (m + 1) + 1), x ^ j + x ^ (m + 1) =
        x * (∑ j ∈ range (2 * m + 1), x ^ j + x ^ m) + 1 + x ^ (2 * m + 2) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 by ring, Finset.sum_range_succ',
        Finset.sum_range_succ _ (2 * m + 1), mul_add, Finset.mul_sum]
      simp only [pow_succ]
      rw [Finset.sum_congr rfl fun j _ => mul_comm (x ^ j) x]
      ring
    rw [hL, ih, Finset.sum_range_succ _ (m + 1)]
    have h1 : x ^ (m + 1) * (x ^ (m + 1))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hx)
    rw [mul_add, mul_add, h1]
    ring

/-- **The neighbour count at every even rank is a sum of boosts**: at rank `2m + 2` the number of isotropic lines mod `p` is
`pᵐ` times the sum of the traces of the boosts by `1, p, …, pᵐ`. -/
theorem photonCount_boosts (m : ℕ) {p : ℕ} (hp : 0 < p) :
    (RH.ShtukaFamily.photonCount (2 * m + 2) p : ℝ) =
      (p : ℝ) ^ m * ∑ j ∈ range (m + 1), (boostMat ((p : ℝ) ^ j)).trace := by
  have hx : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [boostMat_trace]
  rw [← geom_boosts hx m, RH.ShtukaFamily.photonCount, show 2 * m + 2 - 1 = 2 * m + 1 by omega,
    show (2 * m + 2) / 2 - 1 = m by omega]
  push_cast
  rfl

/-- **How many boosts, and how many move**: of the `m + 1` boosts at rank `2m + 2`, exactly `m` are sub-extremal holes (trace
above 2); the one left, `j = 0`, is the extremal one, a double horizon at `½`; and the largest rapidity is `m log p`. -/
theorem boosts_that_move (m : ℕ) {p : ℕ} (hp : 1 < p) :
    (range (m + 1)).card = m + 1 ∧
      {j | j < m + 1 ∧ 4 < (boostMat ((p : ℝ) ^ j)).trace ^ 2}.ncard = m ∧
      (∀ r : ℝ, RH.HeckeHoles.kerrDelta ((boostMat ((p : ℝ) ^ 0)).trace / 4) (√1 / 2) r = (r - 1 / 2) ^ 2) ∧
      IsGreatest ((fun j : ℕ => (j : ℝ) * Real.log p) '' {j | j < m + 1}) (m * Real.log p) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hset : {j | j < m + 1 ∧ 4 < (boostMat ((p : ℝ) ^ j)).trace ^ 2} = ↑(Finset.Icc 1 m) := by
    ext j
    simp only [Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Nat.one_le_iff_ne_zero.2 ?_, by omega⟩
      rintro rfl
      rw [pow_zero, boostMat_trace] at h2
      norm_num at h2
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, boost_hyperbolic (by positivity) (one_lt_pow₀ hp' (by omega)).ne'⟩
  refine ⟨Finset.card_range _, ?_, fun r => ?_, ⟨m, by simp, rfl⟩, ?_⟩
  · rw [hset, Set.ncard_coe_finset, Nat.card_Icc]
    omega
  · rw [pow_zero, boostMat_trace, inv_one, show (1 : ℝ) + 1 = 2 by norm_num]
    exact RH.ModularHole.T_hole r
  · rintro _ ⟨j, hj, rfl⟩
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 hj
    exact mul_le_mul_of_nonneg_right hj' (Real.log_pos hp').le

/-! ## 2. The spin and vertex counts of the thesis -/

/-- **The thesis's two tables are planes in two dimensions that differ by 2.** At `n = 8, 16, 24, 32`: `spinAt n` is the number
of rotation planes of a hole in dimension `n`, and `n/2 − 1`; `vertexAt n` is the number of rotation planes in dimension
`n + 2`, and `n/2`. -/
theorem spin_vertex_planes :
    ∀ n ∈ [8, 16, 24, 32], spinAt n = rotationPlanes n ∧ spinAt n = n / 2 - 1 ∧
      vertexAt n = rotationPlanes (n + 2) ∧ vertexAt n = n / 2 ∧ vertexAt n = spinAt n + 1 := by
  decide

/-- **They count the boosts of the neighbour step.** At each of the four ranks and every prime `p`: the number of isotropic
lines is `p^spin` times a sum over `vertexAt n` boosts, of which `spinAt n` are sub-extremal. -/
theorem spin_vertex_boosts {p : ℕ} (hp : 1 < p) :
    ∀ n ∈ [8, 16, 24, 32],
      (RH.ShtukaFamily.photonCount n p : ℝ) =
          (p : ℝ) ^ spinAt n * ∑ j ∈ range (vertexAt n), (boostMat ((p : ℝ) ^ j)).trace ∧
        {j | j < vertexAt n ∧ 4 < (boostMat ((p : ℝ) ^ j)).trace ^ 2}.ncard = spinAt n ∧
        IsGreatest ((fun j : ℕ => (j : ℝ) * Real.log p) '' {j | j < vertexAt n}) (spinAt n * Real.log p) := by
  have h : ∀ m : ℕ, spinAt (2 * m + 2) = m → vertexAt (2 * m + 2) = m + 1 →
      (RH.ShtukaFamily.photonCount (2 * m + 2) p : ℝ) =
          (p : ℝ) ^ spinAt (2 * m + 2) * ∑ j ∈ range (vertexAt (2 * m + 2)), (boostMat ((p : ℝ) ^ j)).trace ∧
        {j | j < vertexAt (2 * m + 2) ∧ 4 < (boostMat ((p : ℝ) ^ j)).trace ^ 2}.ncard = spinAt (2 * m + 2) ∧
        IsGreatest ((fun j : ℕ => (j : ℝ) * Real.log p) '' {j | j < vertexAt (2 * m + 2)})
          (spinAt (2 * m + 2) * Real.log p) := by
    intro m h1 h2
    rw [h1, h2]
    exact ⟨photonCount_boosts m (by omega), (boosts_that_move m hp).2.1, (boosts_that_move m hp).2.2.2⟩
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact h 3 rfl rfl
  · exact h 7 rfl rfl
  · exact h 11 rfl rfl
  · exact h 15 rfl rfl

open RH.GravityLaw RH.GravityLaw.MyersPerryVacuum in
/-- **The planes are those of vacuum solutions of Einstein's equations.** With `spinAt n` spins, any values, the Myers–Perry
metric has dimension exactly `n` and is vacuum; with `vertexAt n` spins it has dimension exactly `n + 2`, the rank of the
lattice after the plane `U` is added, and is vacuum. -/
theorem spin_vertex_myersPerry :
    ∀ n ∈ [8, 16, 24, 32],
      (2 + (spinAt n + spinAt n) = n ∧
        ∀ (μ : ℝ) (a : Fin (spinAt n) → ℝ) (c : SphereChart (spinAt n)), IsVacuum (mpMetric μ a c) (mpDomain μ a c)) ∧
      (2 + (vertexAt n + vertexAt n) = n + 2 ∧
        Module.finrank ℚ ((Fin n → ℚ) × ℚ × ℚ) = 2 + (vertexAt n + vertexAt n) ∧
        ∀ (μ : ℝ) (a : Fin (vertexAt n) → ℝ) (c : SphereChart (vertexAt n)),
          IsVacuum (mpMetric μ a c) (mpDomain μ a c)) := by
  intro n hn
  have h1 : ∀ n ∈ [8, 16, 24, 32], 2 + (spinAt n + spinAt n) = n ∧ 2 + (vertexAt n + vertexAt n) = n + 2 := by decide
  exact ⟨⟨(h1 n hn).1, fun μ a c => mpMetric_isVacuum μ a c⟩,
    ⟨(h1 n hn).2, (finrank_plus_plane n).trans (h1 n hn).2.symm, fun μ a c => mpMetric_isVacuum μ a c⟩⟩

/-- **The half between them.** Tom's axis count `spinAxis n = (n − 1)/2` is the spin count plus `½` and the vertex count less
`½`; and the thesis's `Σ = S/(d − 2)` is `½` in every even dimension above 2. -/
theorem spin_vertex_half :
    (∀ n ∈ [8, 16, 24, 32], RH.FoldOrbits.spinAxis (n : ℕ) = (spinAt n : ℝ) + 1 / 2 ∧
        RH.FoldOrbits.spinAxis (n : ℕ) = (vertexAt n : ℝ) - 1 / 2) ∧
      ∀ m : ℕ, 0 < m → (rotationPlanes (2 * m + 2) : ℝ) / ((2 * m + 2 : ℕ) - 2 : ℝ) = 1 / 2 := by
  constructor
  · intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> simp only [RH.FoldOrbits.spinAxis, spinAt, vertexAt] <;> norm_num
  · intro m hm
    have h0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [show rotationPlanes (2 * m + 2) = m by unfold rotationPlanes; omega,
      show ((2 * m + 2 : ℕ) - 2 : ℝ) = 2 * m by push_cast; ring]
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero h0) two_ne_zero]
    ring

theorem boost_trace_cosh {p : ℝ} (hp : 0 < p) (j : ℕ) : (boostMat (p ^ j)).trace = 2 * Real.cosh (j * Real.log p) := by
  rw [boostMat_trace, ← Real.log_pow, Real.cosh_log (by positivity)]
  ring

/-- **The same with rapidities**, at every even rank: the number of isotropic lines at rank `2m + 2` is
`pᵐ Σ_{j ≤ m} 2 cosh (j log p)`. At `m = 3` it is `RH.PlaneJoins.e8_count`, the neighbours of `E8`. -/
theorem photonCount_cosh (m : ℕ) {p : ℕ} (hp : 0 < p) :
    (RH.ShtukaFamily.photonCount (2 * m + 2) p : ℝ) =
        (p : ℝ) ^ m * ∑ j ∈ range (m + 1), 2 * Real.cosh (j * Real.log p) ∧
      (RH.GluedGenus.e8Neighbours p : ℝ) =
        (p : ℝ) ^ spinAt 8 * ∑ j ∈ range (vertexAt 8), 2 * Real.cosh (j * Real.log p) := by
  refine ⟨?_, e8_count p hp⟩
  rw [photonCount_boosts m hp, Finset.sum_congr rfl fun j _ => boost_trace_cosh (by exact_mod_cast hp) j]

/-- The counts of `AE3Plane` and `AE3Star`, read in the thesis's tables: at each rank the exponent and the largest `j` are the
spin count, and the number of terms is the vertex count. -/
theorem counts_in_tables {p : ℕ} (hp : 0 < p) :
    (RH.GluedGenus.e8Neighbours p : ℝ) =
        (p : ℝ) ^ spinAt 8 * ∑ j ∈ range (vertexAt 8), 2 * Real.cosh (j * Real.log p) ∧
      (RH.ShtukaFamily.photonCount 16 p : ℝ) =
        (p : ℝ) ^ spinAt 16 * ∑ j ∈ range (vertexAt 16), 2 * Real.cosh (j * Real.log p) ∧
      (RH.ShtukaFamily.photonCount 24 p : ℝ) =
        (p : ℝ) ^ spinAt 24 * ∑ j ∈ range (vertexAt 24), 2 * Real.cosh (j * Real.log p) ∧
      (RH.ShtukaFamily.photonCount 32 p : ℝ) =
        (p : ℝ) ^ spinAt 32 * ∑ j ∈ range (vertexAt 32), 2 * Real.cosh (j * Real.log p) :=
  ⟨e8_count p hp, count_boosts p hp⟩

/-- **At the extremal spin the planes' shares of the mass add to `½`**: for `vertexAt n` equal spins in dimension `n + 2`,
the number of planes times the squared share of the irreducible mass is `½` (`RH.PenroseProcess.extremal_planes_half`). -/
theorem vertex_extremal_half :
    ∀ n ∈ [8, 16, 24, 32], ∀ {R a : ℝ}, 0 < R → a ^ 2 = (2 * ((vertexAt n - 1 : ℕ) : ℝ) + 1) * R ^ 2 →
      (vertexAt n : ℝ) *
        (RH.PenroseProcess.mpIrr (vertexAt n - 1) R a / RH.QueensKerr.mpMass (vertexAt n - 1) R a) ^ 2 = 1 / 2 := by
  intro n hn R a hR ha
  have h := RH.PenroseProcess.extremal_planes_half (vertexAt n - 1) hR ha
  rw [(RH.QueensKerr.partner_planes _).1] at h
  have hv : vertexAt n - 1 + 1 = vertexAt n := by
    have : ∀ n ∈ [8, 16, 24, 32], vertexAt n - 1 + 1 = vertexAt n := by decide
    exact this n hn
  rwa [hv] at h

/-! ## 3. `2160`: the second shell of `E8`, and `4320 = 2 · 2160` -/

theorem ham_int_shell_two : {u : Fin 8 → ℤ | u ∈ constrA hamGen ∧ u ⬝ᵥ u = 8}.ncard = 2160 := by
  have hd : ∀ w ∈ rowCode hamGen, 4 ∣ wt w := fun w hw => doublyEven_of_rows hamGen (by decide +kernel) ham_rows hw
  have h := rA_two hamGen_inj hd
  rw [rA_eq_int, show wcount hamGen 4 = 14 by decide +kernel, show wcount hamGen 8 = 1 by decide +kernel] at h
  exact h

/-- **`2160`, the second shell of `E8`**, on the lattice of the neighbour steps: norm 4 for `½ x · y`. -/
theorem e8_second_shell : {q : Fin 8 → ℚ | q ∈ e8 ∧ halfDot 8 q q = 4}.ncard = 2160 := by
  have h := shell_toQ_ncard cA 4
  rw [← constrA_hamGen] at h
  have h2 := ham_int_shell_two
  rw [constrA_hamGen] at h h2
  exact (by exact_mod_cast h : {q : Fin 8 → ℚ | q ∈ e8 ∧ halfDot 8 q q = 4}.ncard = _).trans h2

/-- A vector of `ℤ⁸` placed in block `j` of `ℤ¹⁶`. -/
def inBlock (j : Fin 2) (u : Fin 8 → ℤ) : Fin (2 * 8) → ℤ := fun i =>
  if ((blockEquiv 8 2).symm i).2 = j then u ((blockEquiv 8 2).symm i).1 else 0

theorem blk_inBlock (j l : Fin 2) (u : Fin 8 → ℤ) : blk l (inBlock j u) = if l = j then u else 0 := by
  funext i
  simp only [blk, inBlock, Equiv.symm_apply_apply]
  split_ifs <;> rfl

theorem inBlock_dot (j : Fin 2) (u : Fin 8 → ℤ) : inBlock j u ⬝ᵥ inBlock j u = u ⬝ᵥ u := by
  rw [dotProduct_blk]
  simp only [blk_inBlock]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

theorem inBlock_injective (j : Fin 2) : Function.Injective (inBlock j) := fun u u' h => by
  have := congrArg (blk j) h
  simpa [blk_inBlock] using this

theorem eq_inBlock {j : Fin 2} {y : Fin (2 * 8) → ℤ} (h : ∀ l, l ≠ j → blk l y = 0) : y = inBlock j (blk j y) := by
  funext i
  obtain ⟨⟨r, l⟩, rfl⟩ := (blockEquiv 8 2).surjective i
  simp only [inBlock, Equiv.symm_apply_apply]
  split_ifs with hl
  · rw [hl]
    rfl
  · exact congrFun (h l hl) r

/-- **`2 · 2160`**: the norm-4 vectors of `E8 ⊕ E8` that lie in one of the two copies of `E8`. -/
theorem one_copy_shell_ncard :
    {y : Fin (2 * 8) → ℤ | y ∈ constrA (hamPow 2) ∧ y ⬝ᵥ y = 8 ∧ ∃ j, ∀ l, l ≠ j → blk l y = 0}.ncard = 2 * 2160 := by
  have hset : {y : Fin (2 * 8) → ℤ | y ∈ constrA (hamPow 2) ∧ y ⬝ᵥ y = 8 ∧ ∃ j, ∀ l, l ≠ j → blk l y = 0} =
      inBlock 0 '' {u | u ∈ constrA hamGen ∧ u ⬝ᵥ u = 8} ∪ inBlock 1 '' {u | u ∈ constrA hamGen ∧ u ⬝ᵥ u = 8} := by
    ext y
    constructor
    · rintro ⟨hy, h8, j, hj⟩
      have hy' := (constrA_blockGen_iff (fun _ : Fin 2 => hamGen) y).1 hy j
      have he := eq_inBlock hj
      have h8' : blk j y ⬝ᵥ blk j y = 8 := by rw [← inBlock_dot j, ← he, h8]
      fin_cases j
      · exact Or.inl ⟨_, ⟨hy', h8'⟩, he.symm⟩
      · exact Or.inr ⟨_, ⟨hy', h8'⟩, he.symm⟩
    · have key : ∀ j : Fin 2, ∀ u : Fin 8 → ℤ, u ∈ constrA hamGen → u ⬝ᵥ u = 8 →
          inBlock j u ∈ constrA (hamPow 2) ∧ inBlock j u ⬝ᵥ inBlock j u = 8 ∧
            ∃ j', ∀ l, l ≠ j' → blk l (inBlock j u) = 0 := by
        intro j u hu h8
        refine ⟨(constrA_blockGen_iff (fun _ : Fin 2 => hamGen) _).2 fun l => ?_, by rw [inBlock_dot, h8],
          j, fun l hl => by rw [blk_inBlock, if_neg hl]⟩
        rw [blk_inBlock]
        split_ifs
        · exact hu
        · exact zero_mem _
      rintro (⟨u, ⟨hu, h8⟩, rfl⟩ | ⟨u, ⟨hu, h8⟩, rfl⟩)
      · exact key 0 u hu h8
      · exact key 1 u hu h8
  have hfin : {u : Fin 8 → ℤ | u ∈ constrA hamGen ∧ u ⬝ᵥ u = 8}.Finite :=
    Set.finite_of_ncard_ne_zero (by rw [ham_int_shell_two]; norm_num)
  rw [hset, Set.ncard_union_eq ?_ (hfin.image _) (hfin.image _), Set.ncard_image_of_injective _ (inBlock_injective 0),
    Set.ncard_image_of_injective _ (inBlock_injective 1), ham_int_shell_two]
  rw [Set.disjoint_left]
  rintro _ ⟨u, ⟨-, h8⟩, rfl⟩ ⟨u', -, h⟩
  have h0 := congrArg (blk 0) h
  rw [blk_inBlock, blk_inBlock, if_neg (by decide), if_pos rfl] at h0
  rw [← h0] at h8
  simp at h8

/-- **`4320 = 2 · 2160` on the lattices**: the Barnes–Wall lattice of rank 16 has as many minimal vectors as `E8 ⊕ E8` has
vectors of the same norm inside one of its two copies of `E8`. -/
theorem bw16_eq_two_e8_shells :
    {y : Fin 16 → ℤ | y ∈ bw16 ∧ y ⬝ᵥ y = 8}.ncard =
        {y : Fin (2 * 8) → ℤ | y ∈ constrA (hamPow 2) ∧ y ⬝ᵥ y = 8 ∧ ∃ j, ∀ l, l ≠ j → blk l y = 0}.ncard ∧
      {y : Fin 16 → ℤ | y ∈ bw16 ∧ y ⬝ᵥ y = 8}.ncard =
        2 * {q : Fin 8 → ℚ | q ∈ e8 ∧ halfDot 8 q q = 4}.ncard := by
  rw [bw16_min_ncard, one_copy_shell_ncard, e8_second_shell]
  exact ⟨rfl, rfl⟩

/-! ## 4. The second shell in frames: `2160 = 16 · 135`, and 135 is the neighbour count at 2 -/

section Frames

open RH.Connect.H4Fold

/-- Splits a list of vectors by the parity of the listed coordinates, and checks that every part has 0 or 16 members. -/
def splitOK : List (Fin 8) → List (Fin 8 → ℤ) → Bool
  | [], l => l.length == 0 || l.length == 16
  | i :: ks, l => splitOK ks (l.filter fun v => v i % 2 == 0) && splitOK ks (l.filter fun v => !(v i % 2 == 0))

theorem splitOK_spec : ∀ (ks : List (Fin 8)) (l : List (Fin 8 → ℤ)), splitOK ks l = true → ∀ v : Fin 8 → ℤ,
    (l.filter fun w => ks.all fun i => (w i % 2 == 0) == (v i % 2 == 0)).length = 0 ∨
      (l.filter fun w => ks.all fun i => (w i % 2 == 0) == (v i % 2 == 0)).length = 16
  | [], l, h, v => by
    have h' : l.length = 0 ∨ l.length = 16 := by simpa [splitOK] using h
    simpa using h'
  | i :: ks, l, h, v => by
    rw [splitOK, Bool.and_eq_true] at h
    by_cases hv : (v i % 2 == 0) = true
    · have := splitOK_spec ks _ h.1 v
      rw [List.filter_filter] at this
      simpa only [List.all_cons, hv, beq_true, Bool.and_comm] using this
    · rw [Bool.not_eq_true] at hv
      have := splitOK_spec ks _ h.2 v
      rw [List.filter_filter] at this
      simpa only [List.all_cons, hv, beq_false, Bool.and_comm] using this

set_option maxRecDepth 100000 in
theorem shell2_split_parity : splitOK (List.finRange 8) shell2 = true := by decide +kernel

theorem redN_eq_iff_parity (w v : Fin 8 → ℤ) :
    redN 8 w = redN 8 v ↔ ((List.finRange 8).all fun i => (w i % 2 == 0) == (v i % 2 == 0)) = true := by
  rw [List.all_eq_true, funext_iff]
  constructor
  · intro h i _
    have := (ZMod.intCast_eq_intCast_iff _ _ 2).1 (h i)
    have h2 : w i % 2 = v i % 2 := this
    rw [h2]
    simp
  · intro h i
    have := h i (List.mem_finRange i)
    rw [redN_apply, redN_apply]
    refine (ZMod.intCast_eq_intCast_iff _ _ 2).2 ?_
    show w i % 2 = v i % 2
    rcases Int.emod_two_eq_zero_or_one (w i) with h1 | h1 <;> rcases Int.emod_two_eq_zero_or_one (v i) with h2 | h2 <;>
      simp [h1, h2] at this ⊢

/-- **Sixteen to a class**: for `v` in the second shell of `E8` (simple-root coordinates), the vectors of the second shell
that are congruent to `v` mod `2 E8` number 16. -/
theorem second_shell_frame {v : Fin 8 → ℤ} (hv : RH.DLadder.Qi v = 4) :
    {w : Fin 8 → ℤ | RH.DLadder.Qi w = 4 ∧ redN 8 w = redN 8 v}.ncard = 16 := by
  have hmem : ∀ w : Fin 8 → ℤ, RH.DLadder.Qi w = 4 ↔ w ∈ shell2 := fun w => by
    have := congrArg (w ∈ ·) shell2_eq
    simpa using this
  have hset : {w : Fin 8 → ℤ | RH.DLadder.Qi w = 4 ∧ redN 8 w = redN 8 v} =
      ↑(shell2.filter fun w => (List.finRange 8).all fun i => (w i % 2 == 0) == (v i % 2 == 0)).toFinset := by
    ext w
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, ← redN_eq_iff_parity, ← hmem]
    rfl
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup (shell2_nodup.filter _)]
  refine (splitOK_spec _ _ shell2_split_parity v).resolve_left fun h => ?_
  rw [List.length_eq_zero_iff] at h
  have hvm : v ∈ shell2.filter fun w => (List.finRange 8).all fun i => (w i % 2 == 0) == (v i % 2 == 0) :=
    List.mem_filter.2 ⟨(hmem v).1 hv, (redN_eq_iff_parity v v).1 rfl⟩
  rw [h] at hvm
  simp at hvm

/-- **The classes are the isotropic lines**: the second shell of `E8` falls into 135 classes mod `2 E8`, and 135 is the number
of 2-neighbours of `E8`, `RH.GluedGenus.e8Neighbours 2`. -/
theorem second_shell_classes :
    (redN 8 '' {v : Fin 8 → ℤ | RH.DLadder.Qi v = 4}).ncard = RH.GluedGenus.e8Neighbours 2 := by
  classical
  have h2160 : {v : Fin 8 → ℤ | RH.DLadder.Qi v = 4}.ncard = 2160 := by
    rw [second_shell.1, second_shell.2.1]
  have hfin : {v : Fin 8 → ℤ | RH.DLadder.Qi v = 4}.Finite := Set.finite_of_ncard_ne_zero (by rw [h2160]; norm_num)
  set S := hfin.toFinset with hS
  have hcard : S.card = 2160 := by rw [← h2160, Set.ncard_eq_toFinset_card _ hfin]
  have hfib := Finset.card_eq_sum_card_image (redN 8) S
  have h16 : ∀ c ∈ S.image (redN 8), (S.filter fun w => redN 8 w = c).card = 16 := by
    intro c hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hc
    rw [← second_shell_frame ((hfin.mem_toFinset).1 hv), ← Set.ncard_coe_finset]
    congr 1
    ext w
    simp [hS]
  rw [Finset.sum_congr rfl h16, Finset.sum_const, smul_eq_mul, hcard] at hfib
  have himg : redN 8 '' {v : Fin 8 → ℤ | RH.DLadder.Qi v = 4} = ↑(S.image (redN 8)) := by
    rw [Finset.coe_image, hS, hfin.coe_toFinset]
  rw [himg, Set.ncard_coe_finset, show RH.GluedGenus.e8Neighbours 2 = 135 by decide]
  omega

/-- **`240`, `2160`, `4320` through the neighbour count at 2**: `2160 = 16 · 135`, `4320 = 32 · 135`, and
`1 + 240/2 + 2160/16 = 256` classes of `E8` mod 2. -/
theorem shells_by_neighbours :
    {q : Fin 8 → ℚ | q ∈ e8 ∧ halfDot 8 q q = 4}.ncard = 16 * RH.GluedGenus.e8Neighbours 2 ∧
      {y : Fin 16 → ℤ | y ∈ bw16 ∧ y ⬝ᵥ y = 8}.ncard = 32 * RH.GluedGenus.e8Neighbours 2 ∧
      1 + {q : Fin 8 → ℚ | q ∈ e8 ∧ halfDot 8 q q = 2}.ncard / 2 +
        {q : Fin 8 → ℚ | q ∈ e8 ∧ halfDot 8 q q = 4}.ncard / 16 = 2 ^ 8 := by
  rw [e8_second_shell, bw16_min_ncard, e8_roots_ncard]
  decide

end Frames

/-! ## 5. `65520` -/

open RH.LeechLock (tau ThetaLeech) in
/-- **`196560 = 3 · 65520`, and where the 3 comes from**: `691/65520` times the number of minimal vectors of Leech is
`1 + 2¹¹ − τ(2) = 2073 = 3 · 691`. -/
theorem leech_65520 :
    RH.LeechLattice.leechMin.ncard = 3 * 65520 ∧
      691 / 65520 * (RH.LeechLattice.leechMin.ncard : ℂ) = 1 + 2 ^ 11 - tau 2 ∧ (1 : ℂ) + 2 ^ 11 - tau 2 = 3 * 691 := by
  have h2 : (1 : ℂ) + 2 ^ 11 - tau 2 = 3 * 691 := by rw [RH.LeechLock.tau_two]; norm_num
  refine ⟨by rw [RH.LeechLattice.leechMin_ncard], ?_, h2⟩
  rw [h2, RH.LeechLattice.leechMin_ncard]
  norm_num

open RH.Rank24Ladder in
/-- **`65520/691` is the average number of roots**, over the 24 classes of rank 24 with their masses; the root counts of the
two classes of the first edge are the counts on the lattices, 0 for `leechQ` and 48 for `N(A₁²⁴)`; and with those counts the
Leech row of the 2-neighbour operator, `98280` steps to itself and `8292375` to `N(A₁²⁴)`, has eigenvalue `4192830`. The
`98280` are the pairs `±x` of minimal vectors, and the two numbers add up to all isotropic lines at rank 24. -/
theorem leech_65520_average :
    (niemeier.map fun L => (L.rootCount : ℚ) / L.aut).sum / (niemeier.map fun L => (1 : ℚ) / L.aut).sum = 65520 / 691 ∧
      RH.LeechLattice.leechMin.ncard = 2 * 98280 ∧ 98280 + 8292375 = RH.ShtukaFamily.photonCount 24 2 ∧
      (98280 : ℚ) * (({q : Fin 24 → ℚ | q ∈ leechQ ∧ halfDot 24 q q = 2}.ncard : ℚ) - 65520 / 691) +
          8292375 * (({q : Fin 24 → ℚ | q ∈ latA RH.LeechLattice.golayLeech ∧ halfDot 24 q q = 2}.ncard : ℚ) - 65520 / 691) =
        4192830 * (({q : Fin 24 → ℚ | q ∈ leechQ ∧ halfDot 24 q q = 2}.ncard : ℚ) - 65520 / 691) := by
  refine ⟨root_average, by rw [RH.LeechLattice.leechMin_ncard], by decide +kernel, ?_⟩
  rw [leechQ_roots, Set.ncard_empty, golay_roots_ncard]
  norm_num

/-! ## 6. The origin document's numbers -/

section Origin

open Thermo47

/-- **The kissing table of the origin document** (`docs/DERIVATION_CHAIN_CLEAN.md`, lines 3973–3979): dimensions 1, 2, 3, 4, 8
with 2, 6, 12, 24, 240. Each is the count of minimal vectors of the tree's lattice in that dimension; 240 is the kissing
number of dimension 8. Beside it the document's `12² = F₁₂ = 144` and `2 · 6 · 12 = 144` (lines 3981, 4859). -/
theorem origin_kissing_table :
    [{y | y ∈ lam 0 ∧ y ⬝ᵥ y = 1}.ncard, {p : ℤ × ℤ | Nhex p = 1}.ncard,
        {v : ℤ × ℤ × ℤ | nrm v = 2 ∧ ssum v % 2 = 0}.ncard, {y | y ∈ lam 2 ∧ y ⬝ᵥ y = 2}.ncard,
        {y | y ∈ lam 3 ∧ y ⬝ᵥ y = 4}.ncard] = [2, 6, 12, 24, 240] ∧
      SpherePacking.kissingNumber 8 = 240 ∧ (12 : ℕ) ^ 2 = Nat.fib 12 ∧ 2 * 6 * 12 = Nat.fib 12 := by
  have h := laminated_ladder_counts
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨-, -, h8, h4, h3, h2, h1⟩ := h
  refine ⟨by rw [h1, h2, h3, h4, h8], RH.PackingJoins.kissingNumber_eight, by decide, by decide⟩

/-- **The document's splittings of the 12.** For every neighbour `v` of a site of the face-centred cubic lattice:
`12 = 1 + 4 + 7` (line 5256: `v` itself, the 4 that touch `v`, the 7 that do not). The three coordinate planes hold 4 each
(lines 5151–5154); by height along an axis they are `4 + 4 + 4` (lines 23870–23873); by layer along `[111]` they are
`3 + 6 + 3`; and there are 48 ordered contacts, `4 · 12` (line 25574). -/
theorem origin_twelve :
    (∀ v ∈ cuboct, (cuboct.filter fun w => w = v).card = 1 ∧ (cuboct.filter fun w => Thermo47.inner v w = 1).card = 4 ∧
        (cuboct.filter fun w => w ≠ v ∧ Thermo47.inner v w ≠ 1).card = 7) ∧
      ((cuboct.filter fun v => v.2.2 = 0).card = 4 ∧ (cuboct.filter fun v => v.2.1 = 0).card = 4 ∧
        (cuboct.filter fun v => v.1 = 0).card = 4) ∧
      ((cuboct.filter fun v => v.2.2 < 0).card = 4 ∧ (cuboct.filter fun v => v.2.2 = 0).card = 4 ∧
        (cuboct.filter fun v => 0 < v.2.2).card = 4) ∧
      ((layer 2 2).card = 3 ∧ (layer 2 0).card = 6 ∧ (layer 2 (-2)).card = 3) ∧
      ((cuboct.product cuboct).filter fun p : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) => Thermo47.inner p.1 p.2 = 1).card = 4 * 12 := by
  decide +kernel

/-- The sites of the face-centred cubic lattice in the cuboctahedron of size `n`. -/
def inCuboct (n : ℤ) (v : ℤ × ℤ × ℤ) : Prop :=
  ssum v % 2 = 0 ∧ |v.1| ≤ n ∧ |v.2.1| ≤ n ∧ |v.2.2| ≤ n ∧ |v.1| + |v.2.1| + |v.2.2| ≤ 2 * n

instance (n : ℤ) : DecidablePred (inCuboct n) := fun v => by unfold inCuboct; infer_instance

/-- **The document's shells** `1 + 12 + 42 = 55` (line 4681) and `147 = 144 + 3`, `92 = 89 + 3` (lines 3982, 4676): the
cuboctahedra of size 0, 1, 2, 3 of the face-centred cubic lattice hold 1, 13, 55 and 147 sites, so the shells hold 1, 12, 42
and 92. -/
theorem origin_shells :
    {v | inCuboct 0 v}.ncard = 1 ∧ {v | inCuboct 1 v}.ncard = 1 + 12 ∧ {v | inCuboct 2 v}.ncard = 1 + 12 + 42 ∧
      {v | inCuboct 3 v}.ncard = 1 + 12 + 42 + 92 ∧ 1 + 12 + 42 + 92 = 12 ^ 2 + 3 := by
  have h : ∀ n : ℤ, n ≤ 3 → {v | inCuboct n v} = ↑((cube 3).filter (inCuboct n)) := by
    intro n hn
    ext v
    obtain ⟨a, b, c⟩ := v
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, mem_cube_vendored]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    obtain ⟨-, h1, h2, h3, -⟩ := h
    have h1' := abs_le.1 (h1.trans hn)
    have h2' := abs_le.1 (h2.trans hn)
    have h3' := abs_le.1 (h3.trans hn)
    push_cast
    exact ⟨h1'.1, h1'.2, h2'.1, h2'.2, h3'.1, h3'.2⟩
  rw [h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num), Set.ncard_coe_finset,
    Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  decide +kernel

open Real in
/-- **The document's `F₄ = φ² + 1/φ²`** (line 10324): 3 is the trace of the golden step of the fold. -/
theorem origin_three : goldenRatio ^ 2 + 1 / goldenRatio ^ 2 = 3 ∧ (boostMat (goldenRatio ^ 2)).trace = Nat.fib 4 := by
  have h := golden_boost_trace3
  refine ⟨?_, by rw [h]; norm_num [Nat.fib]⟩
  rw [boostMat_trace] at h
  rw [one_div]
  exact h

end Origin

end RH.PlaneJoins

#print axioms RH.PlaneJoins.geom_boosts
#print axioms RH.PlaneJoins.photonCount_boosts
#print axioms RH.PlaneJoins.boosts_that_move
#print axioms RH.PlaneJoins.spin_vertex_planes
#print axioms RH.PlaneJoins.spin_vertex_boosts
#print axioms RH.PlaneJoins.spin_vertex_myersPerry
#print axioms RH.PlaneJoins.spin_vertex_half
#print axioms RH.PlaneJoins.photonCount_cosh
#print axioms RH.PlaneJoins.counts_in_tables
#print axioms RH.PlaneJoins.vertex_extremal_half
#print axioms RH.PlaneJoins.e8_second_shell
#print axioms RH.PlaneJoins.one_copy_shell_ncard
#print axioms RH.PlaneJoins.bw16_eq_two_e8_shells
#print axioms RH.PlaneJoins.second_shell_frame
#print axioms RH.PlaneJoins.second_shell_classes
#print axioms RH.PlaneJoins.shells_by_neighbours
#print axioms RH.PlaneJoins.leech_65520
#print axioms RH.PlaneJoins.leech_65520_average
#print axioms RH.PlaneJoins.origin_kissing_table
#print axioms RH.PlaneJoins.origin_twelve
#print axioms RH.PlaneJoins.origin_shells
#print axioms RH.PlaneJoins.origin_three
