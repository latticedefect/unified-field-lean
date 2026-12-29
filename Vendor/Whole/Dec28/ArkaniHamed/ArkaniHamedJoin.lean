import Vendor.Whole.Dec25.PositiveGeometry.LensSturm
import Vendor.Whole.Dec25.PositiveGeometry.PenroseLightCone
import Vendor.Whole.Dec25.PositiveGeometry.PenroseLenses
import Vendor.Whole.Dec28.DensityFabric.GibbsDensity
import Vendor.Whole.Dec28.ArkaniHamed.LoopLight

/-!
# Arkani-Hamed's sign flips, loops, times and `u` variables on the tree's objects

Tom, 2026-12-28: "should we dig in deep into Nima's work and do a through deep dive page on the viewer and start to link more stuff", "you need to read nima's
important work in full", "lets get the important one and work". The papers read and what each states: `literature/papers/arkanihamed_reading_notes.md`.

* **Sign flips are a Morse index.** For `m = 2` the amplituhedron's sector `k` is read off plane vectors with `⟨i i+1⟩ > 0`: the sequence `⟨12⟩, …, ⟨1n⟩` changes sign `k` times
  (Arkani-Hamed, Thomas, Trnka, arXiv:1704.05069, (5.6)). `height_eq`: when `⟨i i+1⟩ = 1` that sequence is the height of the ray through a chain of lenses, the lens at `j` being
  `⟨j j+2⟩`. **`flips_eq_index`**, **`helicity_is_index`**: so the number of flips is the number of negative squares of the chain's form (`RH.LensSturm.chain_index_heights`), for
  any plane vectors with `⟨i i+1⟩ > 0` after a positive scaling.
* **One loop.** The one-loop amplituhedron at `k = 0` (arXiv:1312.2007, §10) is the tree's `amplituhedron 2 2 Z`: `oneLoop_line`, `oneLoop_poles`.
* **Many loops, four particles** (arXiv:1312.2007, (12.1)-(12.3)), in `LoopLight.lean`. **`loop_eq_interval`**: the bracket of two loops is the interval between two points of space-time;
  `loops_meet_iff`: it vanishes exactly when one light ray joins them.
* **Two times** (arXiv:2512.23795). `halfTime`: the sum over half of time of one mode is Euler's factor; **`born`**: the tree's Poisson kernel, the density of a prime, is
  `(1 − r²)` times its square; `half_split`, `full_odd`: the sum over all of time is odd in the energy, so it has no constant term, and half of time has the constant `½`.
* **The `u` variables** (arXiv:1912.11764, (3), (6)). `pentagon_u`: `u₁₃ + u₂₄ u₂₅ = 1` for any five plane vectors. **`frieze_rule`**: on a triangulation's whole numbers the
  neighbouring minors satisfy Conway and Coxeter's rule, the multiplicative form of the kinematic mesh. `golden_u`: at the regular pentagon `u = 1/φ`.

**Triviality check.** `height_eq` is one three-term Plücker relation used at each step; the content of `helicity_is_index` is in `chain_index_heights`. `loop_eq_interval` is a determinant.
`pentagon_u` and `frieze_rule` are the three-term relation. `born` is the definition of the kernel with the denominator read as a norm. What is new is where each is put.

**Elsewhere.** `FlipCount.lean`: the points of `amplituhedron k 2 Z` and `amplituhedron k 4 Z` have exactly `k` flips, and the projection through `Y` to the plane. `HelicityIndex.lean`: so the
index is `k`.

**Not here.** That any of this is an amplitude of a physical theory.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ArkaniHamedJoin

open Matrix RH.PositiveGeometry RH.LensSturm RH.LensLaps YangMills.InertiaFlow
open RH.Hammer.WeilCohnElkies (poissonK)

/-! ## 1. Sign flips are a Morse index -/

/-- The bracket `⟨u v⟩` of two plane vectors. -/
def brk (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- The lens at the place `j`: `⟨j j+2⟩`. -/
def lens (z : ℕ → ℝ × ℝ) (j : ℕ) : ℝ := brk (z j) (z (j + 2))

/-- The number of sign flips of `⟨0 1⟩, ⟨0 2⟩, …, ⟨0 K+1⟩`. -/
def flips (z : ℕ → ℝ × ℝ) (K : ℕ) : ℕ :=
  (Finset.univ.filter fun k : Fin K => brk (z 0) (z ((k : ℕ) + 1)) * brk (z 0) (z ((k : ℕ) + 2)) < 0).card

/-- Three neighbours with unit brackets: `⟨x c⟩ = ⟨a c⟩⟨x b⟩ − ⟨x a⟩`. -/
theorem chain_rec {a b c : ℝ × ℝ} (h1 : brk a b = 1) (h2 : brk b c = 1) (x : ℝ × ℝ) :
    brk x c = brk a c * brk x b - brk x a := by
  simp only [brk] at h1 h2 ⊢
  linear_combination (-(x.1 * c.2 - x.2 * c.1)) * h1 - (x.1 * a.2 - x.2 * a.1) * h2

/-- **The brackets with the first vector are the heights of the ray** through the lenses `⟨j j+2⟩`. -/
theorem height_eq (z : ℕ → ℝ × ℝ) (K : ℕ) (hz : ∀ j ≤ K, brk (z j) (z (j + 1)) = 1) :
    ∀ j, j ≤ K + 1 → brk (z 0) (z j) = solR (lens z) j
  | 0, _ => by
    show (z 0).1 * (z 0).2 - (z 0).2 * (z 0).1 = 0
    ring
  | 1, _ => hz 0 (Nat.zero_le K)
  | j + 2, h => by
    rw [solR_add_two, ← height_eq z K hz (j + 1) (by omega), ← height_eq z K hz j (by omega)]
    exact chain_rec (hz j (by omega)) (hz (j + 1) (by omega)) (z 0)

/-- **Sign flips are negative squares**, for plane vectors with `⟨i i+1⟩ = 1`. -/
theorem flips_eq_index (z : ℕ → ℝ × ℝ) (K : ℕ) (hz : ∀ j ≤ K, brk (z j) (z (j + 1)) = 1)
    (hnz : ∀ j, 1 ≤ j → j ≤ K + 1 → brk (z 0) (z j) ≠ 0) :
    HasNeg (chainOp (lens z) K) (flips z K) ∧ ¬ HasNeg (chainOp (lens z) K) (flips z K + 1) := by
  have hnz' : ∀ j, 1 ≤ j → j ≤ K + 1 → solR (lens z) j ≠ 0 := fun j h1 h2 => by
    rw [← height_eq z K hz j h2]
    exact hnz j h1 h2
  have e : flips z K = (Finset.univ.filter fun k : Fin K =>
      solR (lens z) ((k : ℕ) + 1) * solR (lens z) ((k : ℕ) + 2) < 0).card := by
    unfold flips
    refine congrArg Finset.card (Finset.filter_congr fun k _ => ?_)
    have hk := k.isLt
    rw [height_eq z K hz ((k : ℕ) + 1) (by omega), height_eq z K hz ((k : ℕ) + 2) (by omega)]
  rw [e]
  exact chain_index_heights (lens z) K hnz'

/-- The positive scaling that makes every neighbouring bracket `1`. -/
def scl (z : ℕ → ℝ × ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => (scl z j * brk (z j) (z (j + 1)))⁻¹

/-- The vectors after the scaling. -/
def nrm (z : ℕ → ℝ × ℝ) (j : ℕ) : ℝ × ℝ := (scl z j * (z j).1, scl z j * (z j).2)

theorem brk_nrm (z : ℕ → ℝ × ℝ) (i j : ℕ) : brk (nrm z i) (nrm z j) = scl z i * scl z j * brk (z i) (z j) := by
  simp only [brk, nrm]
  ring

theorem scl_pos (z : ℕ → ℝ × ℝ) (K : ℕ) (hz : ∀ j ≤ K, 0 < brk (z j) (z (j + 1))) : ∀ j, j ≤ K + 1 → 0 < scl z j
  | 0, _ => one_pos
  | j + 1, h => inv_pos.2 (mul_pos (scl_pos z K hz j (by omega)) (hz j (by omega)))

theorem nrm_unit (z : ℕ → ℝ × ℝ) (K : ℕ) (hz : ∀ j ≤ K, 0 < brk (z j) (z (j + 1))) (j : ℕ) (hj : j ≤ K) :
    brk (nrm z j) (nrm z (j + 1)) = 1 := by
  have h := mul_pos (scl_pos z K hz j (by omega)) (hz j hj)
  rw [brk_nrm]
  show scl z j * (scl z j * brk (z j) (z (j + 1)))⁻¹ * brk (z j) (z (j + 1)) = 1
  rw [mul_right_comm, mul_inv_cancel₀ h.ne']

theorem flips_nrm (z : ℕ → ℝ × ℝ) (K : ℕ) (hz : ∀ j ≤ K, 0 < brk (z j) (z (j + 1))) : flips (nrm z) K = flips z K := by
  unfold flips
  refine congrArg Finset.card (Finset.filter_congr fun k _ => ?_)
  have hk := k.isLt
  have h0 := scl_pos z K hz 0 (by omega)
  have h1 := scl_pos z K hz ((k : ℕ) + 1) (by omega)
  have h2 := scl_pos z K hz ((k : ℕ) + 2) (by omega)
  have hP : 0 < scl z 0 * scl z ((k : ℕ) + 1) * (scl z 0 * scl z ((k : ℕ) + 2)) := mul_pos (mul_pos h0 h1) (mul_pos h0 h2)
  rw [brk_nrm, brk_nrm, mul_mul_mul_comm]
  constructor
  · intro h
    by_contra hc
    exact absurd h (not_lt.2 (mul_nonneg hP.le (not_lt.1 hc)))
  · exact fun h => mul_neg_of_pos_of_neg hP h

/-- **The sector `k` of the `m = 2` amplituhedron is a Morse index.** For plane vectors with `⟨i i+1⟩ > 0` and no `⟨0 j⟩` zero, the number of sign flips of `⟨0 1⟩, …, ⟨0 K+1⟩` is
the number of negative squares of a chain of `K` lenses. -/
theorem helicity_is_index (z : ℕ → ℝ × ℝ) (K : ℕ) (hz : ∀ j ≤ K, 0 < brk (z j) (z (j + 1)))
    (hnz : ∀ j, 1 ≤ j → j ≤ K + 1 → brk (z 0) (z j) ≠ 0) :
    HasNeg (chainOp (lens (nrm z)) K) (flips z K) ∧ ¬ HasNeg (chainOp (lens (nrm z)) K) (flips z K + 1) := by
  rw [← flips_nrm z K hz]
  refine flips_eq_index (nrm z) K (nrm_unit z K hz) fun j h1 h2 => ?_
  rw [brk_nrm]
  exact mul_ne_zero (mul_ne_zero (scl_pos z K hz 0 (by omega)).ne' (scl_pos z K hz j h2).ne') (hnz j h1 h2)

/-! ## 2. Loops -/

/-- At `k = 2` the bracket of the tree amplituhedron at `m = 2` is the bracket `⟨A B z z'⟩` of four twistors. -/
theorem bracketTwo_two (Y : Matrix (Fin 2) (Fin (2 + 2)) ℝ) (z z' : Fin 4 → ℝ) : bracketTwo Y z z' = br4 (Y 0) (Y 1) z z' := by
  unfold bracketTwo br4
  congr 1
  ext i j
  fin_cases i
  · exact (addRow_castSucc _ z' 0 j).trans (addRow_castSucc Y z 0 j)
  · exact (addRow_castSucc _ z' 1 j).trans (addRow_castSucc Y z 1 j)
  · exact (addRow_castSucc _ z' 2 j).trans (addRow_last Y z j)
  · exact addRow_last _ z' j

/-- **The one-loop amplituhedron at `k = 0` is `amplituhedron 2 2 Z`**: each of its points is a line `AB` of twistor space. -/
theorem oneLoop_line {n : ℕ} (hn : 4 ≤ n) {Z : Matrix (Fin n) (Fin (2 + 2)) ℝ} (hZ : PosData Z)
    {L : Submodule ℝ (Fin (2 + 2) → ℝ)} (hL : L ∈ amplituhedron 2 2 Z) : Module.finrank ℝ L = 2 :=
  finrank_of_mem hn hZ hL

/-- **The loop's poles are its boundary**: `⟨A B i i+1⟩ ≥ 0`. -/
theorem oneLoop_poles {n : ℕ} {D : Matrix (Fin 2) (Fin n) ℝ} (hD : TNN D) {Z : Matrix (Fin n) (Fin (2 + 2)) ℝ} (hZ : PosData Z)
    {i i' : Fin n} (hi : (i' : ℕ) = i + 1) : 0 ≤ br4 ((D * Z) 0) ((D * Z) 1) (Z i) (Z i') := by
  rw [← bracketTwo_two]
  exact bracket_two_nonneg hD hZ hi

/-! ## 3. Half of time and all of time -/

/-- **Half of time is Euler's factor**: `Σ_{k ≥ 0} (r e^{iθ})^k = (1 − r e^{iθ})⁻¹`. -/
theorem halfTime {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) :
    HasSum (fun k : ℕ => ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ k) (1 - (r : ℂ) * Complex.exp (θ * Complex.I))⁻¹ := by
  refine hasSum_geometric_of_norm_lt_one ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h0]
  exact h1

/-- **Born's rule for one mode**: the density is `(1 − r²)` times the square of the sum over half of time. -/
theorem born (r θ : ℝ) : poissonK r θ = (1 - r ^ 2) * ‖(1 - (r : ℂ) * Complex.exp (θ * Complex.I))⁻¹‖ ^ 2 := by
  have e : ‖(1 - (r : ℂ) * Complex.exp (θ * Complex.I))‖ ^ 2 = 1 - 2 * r * Real.cos θ + r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  rw [norm_inv, inv_pow, e]
  rfl

theorem poissonK_zero {x : ℝ} (hx : x ≠ 1) : poissonK x 0 = (1 + x) / (1 - x) := by
  have h : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  unfold poissonK
  rw [Real.cos_zero, show 1 - 2 * x * 1 + x ^ 2 = (1 - x) * (1 - x) by ring, show 1 - x ^ 2 = (1 + x) * (1 - x) by ring,
    mul_div_mul_right _ _ h]

theorem exp_ne_one {ε : ℝ} (h : ε ≠ 0) : Real.exp ε ≠ 1 := fun e => h (Real.exp_eq_one_iff ε |>.1 e)

/-- **Half of time is one half plus half of all of time.** -/
theorem half_split {ε : ℝ} (h : ε ≠ 0) : (1 - Real.exp (-ε))⁻¹ = 1 / 2 + poissonK (Real.exp (-ε)) 0 / 2 := by
  have hx := exp_ne_one (neg_ne_zero.2 h)
  have h1 : 1 - Real.exp (-ε) ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  rw [poissonK_zero hx]
  field_simp
  ring

/-- **All of time is odd in the energy**, so its expansion at zero energy has no constant term. -/
theorem full_odd {ε : ℝ} (h : ε ≠ 0) : poissonK (Real.exp ε) 0 = -poissonK (Real.exp (-ε)) 0 := by
  have hx := exp_ne_one h
  have hy := exp_ne_one (neg_ne_zero.2 h)
  have h1 : 1 - Real.exp ε ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have h2 : 1 - Real.exp (-ε) ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
  have he : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [poissonK_zero hx, poissonK_zero hy, ← neg_div, div_eq_div_iff h1 h2]
  linear_combination (-2 : ℝ) * he

/-! ## 4. The `u` variables -/

/-- **The `u`-equation of the pentagon**, `u₁₃ + u₂₄ u₂₅ = 1`, for any five plane vectors. -/
theorem pentagon_u (a b c d e : ℝ × ℝ) (h13 : brk a c ≠ 0) (h25 : brk b e ≠ 0) (h24 : brk b d ≠ 0) (h14 : brk a d ≠ 0) :
    brk c e * brk a b / (brk a c * brk b e) +
      brk a d * brk b c / (brk b d * brk a c) * (brk a e * brk b d / (brk b e * brk a d)) = 1 := by
  have h : brk a d * brk b c / (brk b d * brk a c) * (brk a e * brk b d / (brk b e * brk a d)) =
      brk b c * brk a e / (brk a c * brk b e) := by
    field_simp
  rw [h, ← add_div, div_eq_one_iff_eq (mul_ne_zero h13 h25)]
  simp only [brk]
  ring

/-- **Conway and Coxeter's rule on a triangulation**: neighbouring minors of its point of `Gr₊(2, n)` satisfy `Δᵢⱼ Δᵢ₊₁ⱼ₊₁ = Δᵢⱼ₊₁ Δᵢ₊₁ⱼ + 1`. With `u = Δᵢⱼ₊₁ Δᵢ₊₁ⱼ/(Δᵢⱼ Δᵢ₊₁ⱼ₊₁)`
it says `1 − u = 1/(Δᵢⱼ Δᵢ₊₁ⱼ₊₁)`. -/
theorem frieze_rule (T : Tri) {i j : ℕ} (hi : i < T.sides) (hj : j < T.sides) :
    dt (T.vec (1, 0) (0, 1) i) (T.vec (1, 0) (0, 1) j) * dt (T.vec (1, 0) (0, 1) (i + 1)) (T.vec (1, 0) (0, 1) (j + 1)) =
      dt (T.vec (1, 0) (0, 1) i) (T.vec (1, 0) (0, 1) (j + 1)) * dt (T.vec (1, 0) (0, 1) (i + 1)) (T.vec (1, 0) (0, 1) j) + 1 := by
  have h0 : dt (1, 0) (0, 1) = 1 := by decide
  have h1 := T.dt_succ (1, 0) (0, 1) i hi
  have h2 := T.dt_succ (1, 0) (0, 1) j hj
  rw [h0] at h1 h2
  generalize T.vec (1, 0) (0, 1) i = a at *
  generalize T.vec (1, 0) (0, 1) (i + 1) = b at *
  generalize T.vec (1, 0) (0, 1) j = c at *
  generalize T.vec (1, 0) (0, 1) (j + 1) = d at *
  simp only [dt] at *
  linear_combination (c.1 * d.2 - c.2 * d.1) * h1 + h2

/-- **At the regular pentagon every `u` is `1/φ`.** -/
theorem golden_u {u : ℝ} (hu : 0 < u) (h : u + u * u = 1) : u = Real.goldenRatio⁻¹ := by
  have hp := Real.goldenRatio_pos
  have key : ∀ f g : ℝ, f * g = 1 → f ^ 2 = f + 1 → g + g * g = 1 := fun f g h1 hs => by
    linear_combination (f * g + 1 - g) * h1 - g ^ 2 * hs
  have hg := key _ _ (mul_inv_cancel₀ hp.ne') Real.goldenRatio_sq
  have hz : (u - Real.goldenRatio⁻¹) * (u + Real.goldenRatio⁻¹ + 1) = 0 := by linear_combination h - hg
  rcases mul_eq_zero.1 hz with h1 | h1
  · linarith
  · have := inv_pos.2 hp
    linarith

end RH.ArkaniHamedJoin

#print axioms RH.ArkaniHamedJoin.helicity_is_index
#print axioms RH.ArkaniHamedJoin.oneLoop_line
#print axioms RH.ArkaniHamedJoin.oneLoop_poles
#print axioms RH.ArkaniHamedJoin.halfTime
#print axioms RH.ArkaniHamedJoin.born
#print axioms RH.ArkaniHamedJoin.half_split
#print axioms RH.ArkaniHamedJoin.full_odd
#print axioms RH.ArkaniHamedJoin.pentagon_u
#print axioms RH.ArkaniHamedJoin.frieze_rule
#print axioms RH.ArkaniHamedJoin.golden_u
