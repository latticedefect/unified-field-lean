import Vendor.Whole.Jan01.PlaneSeven.Loop
import Vendor.Whole.Dec25.WeakCoupling.SharedLink
import Vendor.Whole.Dec30.WaveSystem.TrackK1.Loops167
import Definitions.Def_QuaternionAlgebra_ReducedNorm

/-!
# The network's loops are turns in SU(2), and the vacuum stands alone at their cells

Tom, 2027-01-01: "does this tie to wilson loops and vaccume", "Put it in Lean".

**Used by name.** The group `SUN 2` of the tree's lattice theory and its matrices (`YMCentre.StrongCoupling.quatMat`, `RH.SharedLink.su2`), the fifteen lattices
(`RH.LevelTheta.shell`, `weight_four_traces`), `RH.WaveSystem.TrackK1.only_vacuum_167`, `RH.PlaneSeven.loops_everywhere`.

**Proved here.**
* `qmat_mul`: a quaternion of the algebra `(−a, −b)` over `ℚ` is a complex `2 × 2` matrix, and products go to products. `toTurn`: one of norm 2, divided by `√2`, is an element
  of `SU(2)`; `W_turn`: half its trace, the value of its Wilson loop, is its real part over `√2`. `turn_word`: two loops one after the other give the product.
* Cells 0 and 14 are rings too (`emb0_mul`, `emb14_mul`), in the algebras `(−1, −167)` and `(−2, −167)`; cell 12 is in `Loop.lean`. So every loop of the network is a turn.
* **`wilson_values`**: the Wilson value `W` of a loop has `W² = 1/2` at cell 0, `1/8` at cell 12 (the `−7` curve), and `W = 0` at cell 14.
* `adjoint_value`: in the adjoint representation the value is `4W² − 1 = trace²/2 − 1`. **`adjoint_sum`**: over the network, each cell divided by its units, they add up to `−1`; twice that
  is the trace `−2` of weight four at 2 (`RH.LevelTheta.weight_four_traces`).
* `loop_count`: the network has four loops, `3 − 1 + 2`: the vacuum's eigenvalue, the golden pair's trace, and 2 for the other twelve waves together.
* **`vacuum_at_loops`**: at every cell that has a loop, the network opened there has the vacuum for its only bound state.

**Triviality.** That a unit quaternion is an element of `SU(2)` is the definition; the values are the traces of `loops_everywhere`. `vacuum_at_loops` joins two theorems: the cells of the
one are the cells of the other. That this is more than a coincidence of three cells is not shown.

**Not here.** The Wilson loops of the lattice theory in four dimensions: no fixed network carries it (`RH.FixedNetwork.no_fixed_network_su`). Nothing on the mass gap.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneSeven

open QuaternionAlgebra RH.LevelTheta RH.AlphaDigits StatementsV3 Matrix
open scoped Quaternion

/-! ## A quaternion as a matrix -/

section turns

variable {a b : ℚ}

/-- The quaternion as a complex matrix. -/
def qmat (q : ℍ[ℚ, -a, -b]) : Matrix (Fin 2) (Fin 2) ℂ :=
  YMCentre.StrongCoupling.quatMat ⟨q.re, √(a : ℝ) * q.imI⟩ ⟨√(b : ℝ) * q.imJ, -(√(a : ℝ) * √(b : ℝ) * q.imK)⟩

/-- **Products go to products.** -/
theorem qmat_mul (ha : 0 ≤ a) (hb : 0 ≤ b) (p q : ℍ[ℚ, -a, -b]) : qmat (p * q) = qmat p * qmat q := by
  have hs : ((a : ℚ) : ℝ) = √(a : ℝ) ^ 2 := (Real.sq_sqrt (by exact_mod_cast ha)).symm
  have ht : ((b : ℚ) : ℝ) = √(b : ℝ) ^ 2 := (Real.sq_sqrt (by exact_mod_cast hb)).symm
  unfold qmat
  generalize √(a : ℝ) = s at *
  generalize √(b : ℝ) = t at *
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [YMCentre.StrongCoupling.quatMat, Matrix.mul_apply, Fin.sum_univ_two, hs, ht] <;> ring

theorem nrd_real (q : ℍ[ℚ, -a, -b]) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (q.re : ℝ) ^ 2 + (√(a : ℝ) * q.imI) ^ 2 + (√(b : ℝ) * q.imJ) ^ 2 + (-(√(a : ℝ) * √(b : ℝ) * q.imK)) ^ 2 = ((nrd q : ℚ) : ℝ) := by
  have hs : √(a : ℝ) ^ 2 = a := Real.sq_sqrt (by exact_mod_cast ha)
  have ht : √(b : ℝ) ^ 2 = b := Real.sq_sqrt (by exact_mod_cast hb)
  simp only [nrd]
  push_cast
  linear_combination ((q.imI : ℝ) ^ 2 + √(b : ℝ) ^ 2 * (q.imK : ℝ) ^ 2) * hs + ((q.imJ : ℝ) ^ 2 + (a : ℝ) * (q.imK : ℝ) ^ 2) * ht

/-- **A quaternion of norm 2 as a turn**: divided by `√2` it is in `SU(2)`. -/
def toTurn (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℍ[ℚ, -a, -b]) (h : nrd q = 2) : SUN 2 :=
  RH.SharedLink.su2 (q.re / √2) (√(a : ℝ) * q.imI / √2) (√(b : ℝ) * q.imJ / √2) (-(√(a : ℝ) * √(b : ℝ) * q.imK) / √2) (by
    have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hn := nrd_real q ha hb
    rw [h] at hn
    simp only [div_pow, h2]
    push_cast at hn
    linarith)

/-- The value of the Wilson loop of a turn: half its trace. -/
def W (U : SUN 2) : ℝ := (Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ)).re / 2

theorem turn_mat (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℍ[ℚ, -a, -b]) (h : nrd q = 2) :
    (toTurn ha hb q h : Matrix (Fin 2) (Fin 2) ℂ) = ((1 / √2 : ℝ) : ℂ) • qmat q := by
  show YMCentre.StrongCoupling.quatMat ⟨q.re / √2, √(a : ℝ) * q.imI / √2⟩ ⟨√(b : ℝ) * q.imJ / √2, -(√(a : ℝ) * √(b : ℝ) * q.imK) / √2⟩ = _
  generalize √(2 : ℝ) = r
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [qmat, YMCentre.StrongCoupling.quatMat] <;> ring

/-- The Wilson value is the real part over `√2`. -/
theorem W_turn (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℍ[ℚ, -a, -b]) (h : nrd q = 2) : W (toTurn ha hb q h) = q.re / √2 := by
  rw [W, turn_mat]
  generalize √(2 : ℝ) = r
  simp [Matrix.trace_fin_two, qmat, YMCentre.StrongCoupling.quatMat]
  ring

/-- **Two loops one after the other**: the product of the turns is the product of the quaternions, over 2. -/
theorem turn_word (ha : 0 ≤ a) (hb : 0 ≤ b) (p q : ℍ[ℚ, -a, -b]) (hp : nrd p = 2) (hq : nrd q = 2) :
    ((toTurn ha hb p hp * toTurn ha hb q hq : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = ((1 / 2 : ℝ) : ℂ) • qmat (p * q) := by
  have h2 : (1 / √2 : ℝ) * (1 / √2) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  rw [Submonoid.coe_mul, turn_mat, turn_mat, qmat_mul ha hb, smul_mul_smul_comm, ← Complex.ofReal_mul, h2]

end turns

/-! ## The cells 0 and 14 -/

/-- Cell 0 in the algebra `i² = −1`, `j² = −167`. -/
def emb0 (x : Fin 4 → ℤ) : ℍ[ℚ, -1, -167] := ⟨-x 0 + x 2 / 2, x 1 - x 3 / 2, -x 2 / 2, -x 3 / 2⟩

/-- Cell 14 in the algebra `i² = −2`, `j² = −167`. -/
def emb14 (x : Fin 4 → ℤ) : ℍ[ℚ, -2, -167] := ⟨-x 0 + x 3 / 2, x 1 + x 2 / 4, -x 3 / 2, -x 2 / 4⟩

theorem emb0_mul (x y : Fin 4 → ℤ) : ∃ z, emb0 x * emb0 y = emb0 z := by
  refine ⟨![-(x 0 * y 0) + x 1 * y 1 - x 1 * y 3 + 42 * (x 2 * y 2) + 42 * (x 3 * y 3), -(x 0 * y 1) - x 1 * y 0 + x 1 * y 2 + 42 * (x 2 * y 3) - 42 * (x 3 * y 2),
    -(x 0 * y 2) - x 1 * y 3 - x 2 * y 0 + x 2 * y 2 + x 3 * y 1, -(x 0 * y 3) + x 1 * y 2 - x 2 * y 1 + x 2 * y 3 - x 3 * y 0], ?_⟩
  ext <;> simp [emb0] <;> ring

theorem emb14_mul (x y : Fin 4 → ℤ) : ∃ z, emb14 x * emb14 y = emb14 z := by
  refine ⟨![-(x 0 * y 0) + 2 * (x 1 * y 1) + x 2 * y 1 + 21 * (x 2 * y 2) + 42 * (x 3 * y 3), -(x 0 * y 1) - x 1 * y 0 - 21 * (x 2 * y 3) + x 3 * y 1 + 21 * (x 3 * y 2),
    -(x 0 * y 2) + 2 * (x 1 * y 3) - x 2 * y 0 + x 2 * y 3 - 2 * (x 3 * y 1), -(x 0 * y 3) - x 1 * y 2 + x 2 * y 1 - x 3 * y 0 + x 3 * y 3], ?_⟩
  ext <;> simp [emb14] <;> ring

theorem nrd_emb0 (x : Fin 4 → ℤ) : nrd (emb0 x) = ((qfZ 0 x : ℤ) : ℚ) / 2 := by
  have h : Gz 0 = !![2, 0, -1, 0; 0, 2, 0, -1; -1, 0, 84, 0; 0, -1, 0, 84] := by decide
  have hq : qfZ 0 x = 2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 84 * x 2 ^ 2 + 84 * x 3 ^ 2 - 2 * (x 0 * x 2) - 2 * (x 1 * x 3) := by
    rw [qfZ, h]; simp [dotProduct, mulVec, Fin.sum_univ_four]; ring
  rw [hq]
  simp only [nrd, emb0]
  push_cast
  ring

theorem nrd_emb14 (x : Fin 4 → ℤ) : nrd (emb14 x) = ((qfZ 14 x : ℤ) : ℚ) / 2 := by
  have h : Gz 14 = !![2, 0, 0, -1; 0, 4, 1, 0; 0, 1, 42, 0; -1, 0, 0, 84] := by decide
  have hq : qfZ 14 x = 2 * x 0 ^ 2 + 4 * x 1 ^ 2 + 42 * x 2 ^ 2 + 84 * x 3 ^ 2 - 2 * (x 0 * x 3) + 2 * (x 1 * x 2) := by
    rw [qfZ, h]; simp [dotProduct, mulVec, Fin.sum_univ_four]; ring
  rw [hq]
  simp only [nrd, emb14]
  push_cast
  ring

theorem nrd_emb12 (x : Fin 4 → ℤ) : nrd (emb x) = ((qfZ 12 x : ℤ) : ℚ) / 2 := by
  rw [qf_twelve]
  simp only [nrd, emb]
  push_cast
  ring

theorem re_emb0 (x : Fin 4 → ℤ) : (emb0 x).re = ((trv 0 ⬝ᵥ x : ℤ) : ℚ) / 2 := by
  have h : trv 0 = ![-2, 0, 1, 0] := by decide
  rw [h]; simp [emb0, dotProduct, Fin.sum_univ_four]; ring

theorem re_emb14 (x : Fin 4 → ℤ) : (emb14 x).re = ((trv 14 ⬝ᵥ x : ℤ) : ℚ) / 2 := by
  have h : trv 14 = ![-2, 0, 0, 1] := by decide
  rw [h]; simp [emb14, dotProduct, Fin.sum_univ_four]; ring

theorem re_emb12 (x : Fin 4 → ℤ) : (emb x).re = ((trv 12 ⬝ᵥ x : ℤ) : ℚ) / 2 := by
  rw [trv_twelve]; simp [emb]; ring

/-! ## The values -/

theorem W_sq {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℍ[ℚ, -a, -b]) (h : nrd q = 2) {t : ℤ} (ht : q.re = (t : ℚ) / 2) :
    W (toTurn ha hb q h) ^ 2 = (t : ℝ) ^ 2 / 8 := by
  rw [W_turn, div_pow, Real.sq_sqrt (by norm_num), ht]
  push_cast
  ring

theorem shell_norm {i : Fin 15} {x : Fin 4 → ℤ} (hx : x ∈ shell i 2) : ((qfZ i x : ℤ) : ℚ) / 2 = 2 := by
  rw [(mem_shell_iff i 2 (by norm_num) x).1 hx]; norm_num

/-- **The Wilson values of the network's loops**: `W² = 1/2` at cell 0, `1/8` at cell 12, and `W = 0` at cell 14. -/
theorem wilson_values :
    (∀ x ∈ shell 0 2, ∃ h : nrd (emb0 x) = 2, W (toTurn (by norm_num) (by norm_num) (emb0 x) h) ^ 2 = 1 / 2) ∧
      (∀ x ∈ shell 12 2, ∃ h : nrd (emb x) = 2, W (toTurn (by norm_num) (by norm_num) (emb x) h) ^ 2 = 1 / 8) ∧
      (∀ x ∈ shell 14 2, ∃ h : nrd (emb14 x) = 2, W (toTurn (by norm_num) (by norm_num) (emb14 x) h) = 0) := by
  refine ⟨fun x hx => ⟨(nrd_emb0 x).trans (shell_norm hx), ?_⟩, fun x hx => ⟨(nrd_emb12 x).trans (shell_norm hx), ?_⟩, fun x hx => ⟨(nrd_emb14 x).trans (shell_norm hx), ?_⟩⟩
  · rw [W_sq _ _ _ _ (re_emb0 x)]
    rcases loops_everywhere 0 x hx with h | h | h
    · have : ((trv 0 ⬝ᵥ x : ℤ) : ℝ) ^ 2 = 4 := by exact_mod_cast (show (trv 0 ⬝ᵥ x) ^ 2 = 4 by linarith [h.2])
      rw [this]; norm_num
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  · rw [W_sq _ _ _ _ (re_emb12 x)]
    rcases loops_everywhere 12 x hx with h | h | h
    · exact absurd h.1 (by decide)
    · have : ((trv 12 ⬝ᵥ x : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast (show (trv 12 ⬝ᵥ x) ^ 2 = 1 by linarith [h.2])
      rw [this]
    · exact absurd h.1 (by decide)
  · refine pow_eq_zero_iff (two_ne_zero) |>.1 ?_
    rw [W_sq _ _ _ _ (re_emb14 x)]
    rcases loops_everywhere 14 x hx with h | h | h
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · have : ((trv 14 ⬝ᵥ x : ℤ) : ℝ) ^ 2 = 0 := by exact_mod_cast (show (trv 14 ⬝ᵥ x) ^ 2 = 0 by linarith [h.2])
      rw [this]; norm_num

/-- The value of a loop in the adjoint representation, from the lattice: `trace²/2 − 1`. -/
def adj (i : Fin 15) (x : Fin 4 → ℤ) : ℚ := ((trv i ⬝ᵥ x : ℤ) : ℚ) ^ 2 / 2 - 1

/-- It is `4W² − 1`, the character of the adjoint representation of `SU(2)` at the turn. -/
theorem adjoint_value {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℍ[ℚ, -a, -b]) (h : nrd q = 2) {i : Fin 15} {x : Fin 4 → ℤ} (ht : q.re = ((trv i ⬝ᵥ x : ℤ) : ℚ) / 2) :
    4 * W (toTurn ha hb q h) ^ 2 - 1 = ((adj i x : ℚ) : ℝ) := by
  rw [W_sq ha hb q h ht, adj]
  push_cast
  ring

set_option maxRecDepth 100000 in
/-- **The adjoint Wilson loops of the network add up to `−1`**, each cell divided by its number of units. -/
theorem adjoint_sum : ∑ i, (∑ x ∈ shell i 2, adj i x) / ((shell i 1).card : ℚ) = -1 := by decide +kernel

/-- **Four loops**: `3` from the vacuum, `−1` from the golden pair, `2` from the other twelve waves together. -/
theorem loop_count : RH.Thesis.Framework.Brandt.B167.trace = 4 ∧ RH.Thesis.Framework.Brandt.B167.trace = nc + rGolden + 2 := by
  have h : RH.Thesis.Framework.Brandt.B167.trace = 4 := by decide +kernel
  exact ⟨h, by rw [h, nc_eq, rGolden_eq]; norm_num⟩

/-! ## The vacuum -/

/-- **At every cell with a loop the vacuum is the only bound state** of the network opened there. -/
theorem vacuum_at_loops (c : Fin 15) (hc : (shell c 2).Nonempty) {z : ℂ} (hz : ‖z‖ < 1)
    (h : Polynomial.eval z (RH.WaveSystem.TrackJ2.Pz RH.OpenEnd.At167.B c ((√2 : ℝ) : ℂ)) = 0) : z = ((√2 : ℝ) : ℂ)⁻¹ := by
  obtain ⟨x, hx⟩ := hc
  refine RH.WaveSystem.TrackK1.only_vacuum_167 c ?_ hz h
  rcases loops_everywhere c x hx with h | h | h
  · exact Or.inl h.1
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr h.1)

end RH.PlaneSeven
