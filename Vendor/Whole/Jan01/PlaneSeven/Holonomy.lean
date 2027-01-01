import Vendor.Whole.Jan01.PlaneSeven.Winding
import Vendor.Whole.Jan01.PlaneSeven.CellCurve

/-!
# The first two holonomies at cell 12 that do not commute

Tom, 2027-01-01: "its holonomy", "find the two walks that don't commute".

A closed walk of length `n` at a cell of `B₂(167)` carries the curve round to itself by an endomorphism of degree `2ⁿ`, an element of norm `2ⁿ` of the cell's ring. At cell 12 that ring is the
lattice `Gz 12`, the endomorphism ring of the `−7` curve (`cell_twelve_is_cm7`). Its holonomies are:

* **`commutes_iff`**: an element commutes with the loop `λ` exactly when its last two coordinates vanish, when it is in `ℤ[λ]`.
* **`short_walks_commute`**: every element of norm `2ⁿ`, `n ≤ 5`, is in `ℤ[λ]`: the walks of length at most 5 stay on the loop, and their holonomies commute.
* **`mu_walk`**: `μ = (2, 4, 1, 0)` has norm `2⁶`, is not twice another element, and does not commute with `λ`. `mu_third`: `μ² + 8μ + 64 = 0`, so `μ³ = 512`: it is 8 times a third of a turn.
* **`mu_turn`**: as an element of `SU(2)`, `μ/8` has order 3 and Wilson value `−1/2`; the loop's turn has none (`never_round`). **`turns_dont_commute`**: the two turns do not commute, and
  `commutator_wilson`: the Wilson value of their commutator is `89/256`.
* `path_to_eleven`: cell 11 is three steps from cell 12 by exactly one path, `12 → 9 → 2 → 11`; it is `j = 0`, the curve with multiplication by `ℤ[ω]`, and the only cell with six units
  (`eleven_units`).

**Reading, not proved here.** `μ` is the walk `12 → 9 → 2 → 11 → 2 → 9 → 12` with the turn `ω` of the curve `j = 0` in the middle: it has degree `2³ · 2³`, and `μ/8` is a third of a turn,
as `ω` is. The identification of the endomorphism needs the isogenies between the two curves, which are not in the tree. The `ℤ[ω]` of cell 11 is the lattice of the seven-colouring
(`RH.PlaneSeven.colour`).

**Triviality.** `commutes_iff` is six linear equations; `short_walks_commute` is `14 · qf = 7a² + b² + 1169 x₃² + 167 (x₃ − 2x₂)²`, with a finite check at norm 32.

**Not here.** Curvature: a graph has loops and no squares to fill them, so this is holonomy and not a gauge field. The 4D lattice, and the gap.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneSeven

open QuaternionAlgebra RH.LevelTheta StatementsV3 Matrix
open scoped Quaternion

/-- The loop `λ` in the lattice of cell 12. -/
def lamv : Fin 4 → ℤ := ![-1, 1, 0, 0]

/-- The walk of length 6. -/
def mu : Fin 4 → ℤ := ![2, 4, 1, 0]

theorem emb_injective : Function.Injective emb := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [emb] at h0 h1 h2 h3
  have e3 : x 3 = y 3 := by exact_mod_cast (show (x 3 : ℚ) = y 3 by linarith)
  have e2 : x 2 = y 2 := by exact_mod_cast (show (x 2 : ℚ) = y 2 by
    have : (x 3 : ℚ) = y 3 := by exact_mod_cast e3
    linarith)
  have e1 : x 1 = y 1 := by exact_mod_cast (show (x 1 : ℚ) = y 1 by
    have : (x 3 : ℚ) = y 3 := by exact_mod_cast e3
    have : (x 2 : ℚ) = y 2 := by exact_mod_cast e2
    linarith)
  have e0 : x 0 = y 0 := by exact_mod_cast (show (x 0 : ℚ) = y 0 by
    have : (x 3 : ℚ) = y 3 := by exact_mod_cast e3
    have : (x 1 : ℚ) = y 1 := by exact_mod_cast e1
    linarith)
  funext i
  fin_cases i <;> assumption

/-- **An element commutes with the loop exactly when it is in `ℤ[λ]`.** -/
theorem commutes_iff (x : Fin 4 → ℤ) : emb lamv * emb x = emb x * emb lamv ↔ x 2 = 0 ∧ x 3 = 0 := by
  rw [emb_mul, emb_mul]
  constructor
  · intro h
    have h' := emb_injective h
    have a2 := congrFun h' 2
    have a3 := congrFun h' 3
    have a1 := congrFun h' 1
    simp [prod12, lamv] at a1 a2 a3
    omega
  · rintro ⟨h2, h3⟩
    congr 1
    funext i
    fin_cases i <;> simp [prod12, lamv, h2, h3] <;> ring

/-- `14 · qf = 7a² + b² + 1169 x₃² + 167 (x₃ − 2x₂)²`. -/
theorem qf_split (x : Fin 4 → ℤ) : 14 * qfZ 12 x =
    7 * (-2 * x 0 - x 1 - x 3) ^ 2 + (7 * x 1 - 2 * x 2 + x 3) ^ 2 + 1169 * x 3 ^ 2 + 167 * (x 3 - 2 * x 2) ^ 2 := by
  rw [qf_twelve]; ring

theorem no_228 (a b : ℤ) : 7 * a ^ 2 + b ^ 2 ≠ 228 := by
  intro h
  have ha' : -5 ≤ a ∧ a ≤ 5 := ⟨by nlinarith, by nlinarith⟩
  have hb' : -15 ≤ b ∧ b ≤ 15 := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨a1, a2⟩ := ha'
  obtain ⟨b1, b2⟩ := hb'
  interval_cases a <;> interval_cases b <;> omega

/-- **The walks of length at most 5 stay on the loop**: every element of norm `2ⁿ`, `n ≤ 5`, is in `ℤ[λ]`. -/
theorem short_walks_commute (x : Fin 4 → ℤ) {n : ℕ} (hn : n ≤ 5) (hx : qfZ 12 x = 2 * 2 ^ n) : x 2 = 0 ∧ x 3 = 0 := by
  have hs := qf_split x
  rw [hx] at hs
  have hp : (2 : ℤ) ^ n ≤ 32 := by
    calc (2 : ℤ) ^ n ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) hn
      _ = 32 := by norm_num
  have hq : 0 ≤ (7 * (-2 * x 0 - x 1 - x 3) ^ 2 + (7 * x 1 - 2 * x 2 + x 3) ^ 2 : ℤ) := by positivity
  have h3 : x 3 = 0 := by
    by_contra h
    have : 1 ≤ x 3 ^ 2 := by have := sq_pos_of_ne_zero h; omega
    nlinarith [sq_nonneg (x 3 - 2 * x 2)]
  refine ⟨?_, h3⟩
  rw [h3] at hs
  by_contra h2
  have h4 : 1 ≤ x 2 ^ 2 := by have := sq_pos_of_ne_zero h2; omega
  have h6 : 668 * x 2 ^ 2 ≤ 896 := by nlinarith
  have h5 : x 2 ^ 2 ≤ 1 := by
    generalize x 2 ^ 2 = s at h6 ⊢
    omega
  have hn5 : n = 5 := by
    by_contra hne
    have : (2 : ℤ) ^ n ≤ 16 := by
      calc (2 : ℤ) ^ n ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 16 := by norm_num
    nlinarith
  subst hn5
  have hsq : x 2 ^ 2 = 1 := le_antisymm h5 h4
  exact no_228 (-2 * x 0 - x 1 - 0) (7 * x 1 - 2 * x 2 + 0) (by linear_combination -hs - 668 * hsq)

/-- **The walk of length 6**: norm `2⁶`, not twice another element, and not in `ℤ[λ]`. -/
theorem mu_walk : qfZ 12 mu = 2 * 2 ^ 6 ∧ ¬ (∀ i, 2 ∣ mu i) ∧ emb lamv * emb mu ≠ emb mu * emb lamv := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  have := (commutes_iff mu).1 h; simp [mu] at this

/-- **`μ` is eight times a third of a turn**: `μ² + 8μ + 64 = 0` and `μ³ = 512`. -/
theorem mu_third : emb mu * emb mu + 8 * emb mu + 64 = 0 ∧ emb mu ^ 3 = 512 := by
  constructor
  · ext <;> simp [emb, mu] <;> norm_num
  · rw [pow_succ, pow_two]
    ext <;> simp [emb, mu] <;> norm_num

/-! ## As turns -/

/-- A quaternion of norm `c²` as a turn: divided by `c`. -/
def turnOf {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℍ[ℚ, -a, -b]) {c : ℝ} (hc : 0 < c) (h : ((nrd q : ℚ) : ℝ) = c ^ 2) : SUN 2 :=
  RH.SharedLink.su2 (q.re / c) (√(a : ℝ) * q.imI / c) (√(b : ℝ) * q.imJ / c) (-(√(a : ℝ) * √(b : ℝ) * q.imK) / c) (by
    have hn := nrd_real q ha hb
    rw [h] at hn
    have hc0 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    simp only [div_pow]
    rw [← add_div, ← add_div, ← add_div, div_eq_one_iff_eq hc0]
    linarith)

theorem turnOf_mat {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℍ[ℚ, -a, -b]) {c : ℝ} (hc : 0 < c) (h : ((nrd q : ℚ) : ℝ) = c ^ 2) :
    (turnOf ha hb q hc h : Matrix (Fin 2) (Fin 2) ℂ) = ((1 / c : ℝ) : ℂ) • qmat q := by
  show YMCentre.StrongCoupling.quatMat ⟨q.re / c, √(a : ℝ) * q.imI / c⟩ ⟨√(b : ℝ) * q.imJ / c, -(√(a : ℝ) * √(b : ℝ) * q.imK) / c⟩ = _
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [qmat, YMCentre.StrongCoupling.quatMat] <;> ring

theorem qmat_star {a b : ℚ} (q : ℍ[ℚ, -a, -b]) : star (qmat q) = qmat (star q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [qmat, YMCentre.StrongCoupling.quatMat, Matrix.star_apply] <;> ring

theorem qmat_one {a b : ℚ} : qmat (1 : ℍ[ℚ, -a, -b]) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [qmat, YMCentre.StrongCoupling.quatMat]

theorem qmat_natCast {a b : ℚ} (n : ℕ) : qmat (n : ℍ[ℚ, -a, -b]) = (n : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [qmat, YMCentre.StrongCoupling.quatMat]

theorem qmat_injective {a b : ℚ} (ha : 0 < a) (hb : 0 < b) : Function.Injective (qmat : ℍ[ℚ, -a, -b] → _) := by
  intro p q h
  have h00 := congrFun (congrFun h 0) 0
  have h10 := congrFun (congrFun h 1) 0
  have sa : 0 < √(a : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast ha)
  have sb : 0 < √(b : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hb)
  simp only [qmat, YMCentre.StrongCoupling.quatMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Complex.mk.injEq] at h00 h10
  obtain ⟨r0, r1⟩ := h00
  obtain ⟨r2, r3⟩ := h10
  have e1 : (p.imI : ℝ) = q.imI := mul_left_cancel₀ sa.ne' r1
  have e2 : (p.imJ : ℝ) = q.imJ := mul_left_cancel₀ sb.ne' r2
  have e3 : (p.imK : ℝ) = q.imK := mul_left_cancel₀ (mul_pos sa sb).ne' (by linarith)
  ext
  · exact_mod_cast r0
  · exact_mod_cast e1
  · exact_mod_cast e2
  · exact_mod_cast e3

theorem mu_qf : qfZ 12 mu = 128 := by decide

theorem mu_nrd : ((nrd (emb mu) : ℚ) : ℝ) = (8 : ℝ) ^ 2 := by
  rw [nrd_emb12, mu_qf]; norm_num

/-- The turn of the long walk. -/
def muTurn : SUN 2 := turnOf (a := 7) (b := 167) (by norm_num) (by norm_num) (emb mu) (by norm_num) mu_nrd

theorem lam_shell : lamv ∈ shell 12 2 := by decide +kernel

/-- The turn of the loop. -/
def lamTurn : SUN 2 := loopTurn lam_shell

theorem muTurn_mat : (muTurn : Matrix (Fin 2) (Fin 2) ℂ) = ((1 / 8 : ℝ) : ℂ) • qmat (emb mu) := turnOf_mat _ _ _ _ _

theorem qmat_pow (n : ℕ) (q : ℍ[ℚ, -7, -167]) : qmat q ^ n = qmat (q ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, qmat_one]
  | succ k ih => rw [pow_succ, ih, ← qmat_mul (by norm_num) (by norm_num), pow_succ]

theorem W_one : W (1 : SUN 2) = 1 := by simp [W]

theorem mu_W : W muTurn = -1 / 2 := by
  rw [W, muTurn_mat]
  simp [qmat, YMCentre.StrongCoupling.quatMat, Matrix.trace_fin_two, emb, mu]
  norm_num

/-- **The long walk is a third of a turn**: its turn has order 3 and Wilson value `−1/2`. -/
theorem mu_turn : muTurn ^ 3 = 1 ∧ muTurn ≠ 1 ∧ W muTurn = -1 / 2 := by
  refine ⟨Subtype.ext ?_, fun h => ?_, mu_W⟩
  · rw [SubmonoidClass.coe_pow, OneMemClass.coe_one, muTurn_mat, smul_pow, qmat_pow, mu_third.2,
      show (512 : ℍ[ℚ, -7, -167]) = ((512 : ℕ) : ℍ[ℚ, -7, -167]) from (Nat.cast_ofNat).symm, qmat_natCast, smul_smul]
    push_cast
    norm_num
  · have := mu_W
    rw [h, W_one] at this
    norm_num at this

theorem lamTurn_mat : (lamTurn : Matrix (Fin 2) (Fin 2) ℂ) = ((1 / √2 : ℝ) : ℂ) • qmat (emb lamv) :=
  turn_mat (a := 7) (b := 167) (by norm_num) (by norm_num) (emb lamv) (loop_norm lam_shell)

/-- **The two turns do not commute.** -/
theorem turns_dont_commute : lamTurn * muTurn ≠ muTurn * lamTurn := by
  intro h
  have h' := congrArg (fun U : SUN 2 => (U : Matrix (Fin 2) (Fin 2) ℂ)) h
  simp only [Submonoid.coe_mul] at h'
  rw [lamTurn_mat, muTurn_mat, smul_mul_smul_comm, smul_mul_smul_comm, ← qmat_mul (by norm_num) (by norm_num),
    ← qmat_mul (by norm_num) (by norm_num), mul_comm ((1 / 8 : ℝ) : ℂ) ((1 / √2 : ℝ) : ℂ)] at h'
  have hc : ((1 / √2 : ℝ) : ℂ) * ((1 / 8 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (Complex.ofReal_ne_zero.2 (by norm_num))
  exact mu_walk.2.2 (qmat_injective (by norm_num) (by norm_num) (smul_right_injective _ hc h'))

/-- **The Wilson value of their commutator is `89/256`.** -/
theorem commutator_wilson : W (lamTurn * muTurn * lamTurn⁻¹ * muTurn⁻¹) = 89 / 256 := by
  have hinv : ∀ A : SUN 2, ((A⁻¹ : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = star (A : Matrix (Fin 2) (Fin 2) ℂ) := fun _ => rfl
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : ((lamTurn * muTurn * lamTurn⁻¹ * muTurn⁻¹ : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((1 / 128 : ℝ) : ℂ) • qmat (emb lamv * emb mu * star (emb lamv) * star (emb mu)) := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, hinv, hinv, lamTurn_mat, muTurn_mat, StarModule.star_smul, StarModule.star_smul,
      qmat_star, qmat_star]
    simp only [Complex.star_def, Complex.conj_ofReal]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, ← qmat_mul (by norm_num) (by norm_num),
      ← qmat_mul (by norm_num) (by norm_num), ← qmat_mul (by norm_num) (by norm_num)]
    congr 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    field_simp
    rw [h2]
    norm_num
  rw [W, e]
  simp [qmat, YMCentre.StrongCoupling.quatMat, Matrix.trace_fin_two, emb, lamv, mu]
  norm_num

/-! ## Where the walk goes -/

/-- **Cell 11 is three steps away, by one path**: `12 → 9 → 2 → 11`. -/
theorem path_to_eleven : RH.Thesis.Framework.Brandt.B167 12 9 = 1 ∧ RH.Thesis.Framework.Brandt.B167 9 2 = 1 ∧ RH.Thesis.Framework.Brandt.B167 2 11 = 1 ∧
    RH.Thesis.Framework.Brandt.B167 12 11 = 0 ∧ (RH.Thesis.Framework.Brandt.B167 ^ 2) 12 11 = 0 ∧ (RH.Thesis.Framework.Brandt.B167 ^ 3) 12 11 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **Cell 11 is `j = 0` and the only cell with six units**: the curve with a third of a turn. -/
theorem eleven_units : RH.SupersingularJ.jss 11 = 0 ∧ (shell 11 1).card = 6 ∧ ∀ i, i ≠ 11 → (shell i 1).card ≤ 4 := by
  refine ⟨RH.SupersingularJ.jss_cm.2.2.1, by decide +kernel, by decide +kernel⟩

end RH.PlaneSeven
