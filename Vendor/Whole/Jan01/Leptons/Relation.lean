import Vendor.Whole.Jan01.Leptons.Fields

/-!
# The charged leptons have the masses of the down quarks, for all Higgs values

**In plain words.** The electron and the anti-down quark are one step of a root of `SO(10)` apart (`lq_moves`), and the neutral Higgs fields do not notice that step (`neutral_iff_four`). So a coupling that this step keeps cannot tell them apart.

* `across`: if `T` is kept by the step of `r`, and `r` moves `x` and `y` and not `z`, then `T(x + r, y, z) = ± T(x, y + r, z)`.
* **`relation`**: for every coupling kept by that one step, and all Higgs values, the lepton matrix is the matrix of the down quarks with the two places of the coupling exchanged, up to a sign for each field. No other part of `E₆` or of the families is used.
* **`electron_is_down`**: with the coupling of `E₈`, which only changes its sign when two fields are exchanged, `M_e = ± M_dᵀ ±`. **`same_levels`**: so `M_e M_e†` and `M_d M_d†` have the same characteristic polynomial, for all values of all Higgs fields: the six charged leptons have the masses of the six down quarks.
* **`lepton_escapes`**: in particular the leptons escape the rule of two equal masses, with the values that do it for the down quarks: squared levels `1, φ², φ⁻²`.
* **`seven_slots`**: with any of the seven couplings of `SU(3) × SO(10)` the relation stays, if the places are exchanged: the leptons in the places (first, second) have the levels of the down quarks in the places (second, first), and the other way round.
* **`product_stays`**: and with the places as they stand the product of the six masses is still the same. **`agree_iff`**: all levels agree for all Higgs values exactly when the two numbers for `16·10·16` and `10·16·16` have the same size. `one_field`: so they agree whenever the coupling is the same when its places go round, as for one field.

**What it teaches.** The equality is not a property of `E₈`'s one number. It is the symmetry between three colours and a fourth, and it holds as long as that step is kept in the coupling and the neutral Higgs values are in the 27.

**Against experiment.** It is not what is measured. It would say `m_e = m_d`, `m_μ = m_s`, `m_τ = m_b` at the scale of the symmetry. In the running of the strong force the ratios of the first two families stay nearly fixed, and `m_μ/m_e` is about 207 while `m_s/m_d` is about 20. Since the relation holds for all values, no choice of Higgs values in the 27 repairs it: the step has to be broken by something else. That is known for `SU(5)` and `E₆` models, and it is so here.

**What is not here.** `E₈`'s coupling changes its sign when two fields are exchanged. So with one set of 81 fields in both places the mass terms cancel, and the first and the second place have to be two different sets, as they are in all the files of this line (`RH.FamilyCoupling.masses`, `RH.FourColours.down_escapes`). Loops, and the values of the Higgs fields, are not here either.

**Triviality check.** `across` is one line of the action of a root. New for the tree's objects are that it holds for all four Higgs values at once, that it needs only one root, what the seven couplings leave of it, and `agree_iff`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Leptons

open Finset Matrix RH.GluedGenus RH.ThesisCh8
open RH.FamilyCoupling RH.FourColours

/-! ## 1. One step, two fields -/

/-- A coupling kept by the step of one root. -/
def KeptBy (T : V8 → V8 → V8 → ℂ) (r : V8) : Prop := ∀ x y z, Matter x → Matter y → Matter z → turned T r x y z = 0

/-- **A step that moves `x` and `y` and not `z`.** -/
theorem across {T : V8 → V8 → V8 → ℂ} {r x y z : V8} (K : KeptBy T r) (hr : Gauge r) (hx : Matter x) (hy : Matter y) (hz : Matter z) (h1 : ip r x = -4) (h2 : ip r y = -4) (h3 : ip r z = 0) :
    T (x + r) y z = -sgn r x * T x (y + r) z * sgn r y := by
  have t := K x y z hx hy hz
  have n : ¬ Matter (z + r) := fun c => by have := (step_iff hr hz).1 c; omega
  rw [turned, if_pos (step hr hx h1), if_pos (step hr hy h2), if_neg n, add_zero] at t
  linear_combination sgn r x * t - T (x + r) y z * sgn_sq r x

/-- The same for the mass matrices of the families, if the step leaves the families alone. -/
theorem across_mass {T : V8 → V8 → V8 → ℂ} {r x y z : V8} (K : KeptBy T r) (hr : Gauge r) (r0 : r 0 = 0 ∧ r 1 = 0 ∧ r 2 = 0) (hx : Matter x ∧ fam 0 x) (hy : Matter y ∧ fam 0 y) (hz : Matter z ∧ fam 0 z)
    (h1 : ip r x = -4) (h2 : ip r y = -4) (h3 : ip r z = 0) (v : Fin 3 → ℂ) (a b : Fin 3) :
    massMatrix T (x + r) y z v a b = -sgn r (x + sh a) * massMatrix T x (y + r) z v a b * sgn r (y + sh b) := by
  have s : ∀ a, ip r (sh a) = 0 := fun a => by
    rw [ip_expand, r0.1, r0.2.1, r0.2.2]; fin_cases a <;> simp [sh]
  simp only [massMatrix, of_apply, mul_sum, sum_mul]
  refine sum_congr rfl fun c _ => ?_
  have e := across K hr (copy hx.1 hx.2 a) (copy hy.1 hy.2 b) (copy hz.1 hz.2 c) (by rw [ip_add_right, h1, s]; rfl) (by rw [ip_add_right, h2, s]; rfl) (by rw [ip_add_right, h3, s]; rfl)
  rw [add_right_comm x, add_right_comm y] at e
  rw [e]; ring

/-! ## 2. The matrices -/

/-- The mass matrix of two lists of two fields in three families. -/
def pairMatrix (T : V8 → V8 → V8 → ℂ) (x y : Fin 2 → V8) (z : Fin 2 → Fin 2 → V8) (v : Fin 2 → Fin 2 → Fin 3 → ℂ) : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ :=
  of fun p q => massMatrix T (x p.1) (y q.1) (z p.1 q.1) (v p.1 q.1) p.2 q.2

/-- **The charged leptons**, for the values `v` of the neutral Higgs fields, the same `v` as in `downMatrix`. -/
def leptonMatrix (T : V8 → V8 → V8 → ℂ) (v : Fin 2 → Fin 2 → Fin 3 → ℂ) := pairMatrix T leps antileps (fun i j => neutralHiggs j i) fun i j => v j i
/-- The charged leptons with the fields of charge `+1` in the first place. -/
def leptonSwap (T : V8 → V8 → V8 → ℂ) (v : Fin 2 → Fin 2 → Fin 3 → ℂ) := pairMatrix T antileps leps neutralHiggs v
/-- The down quarks with the antiquarks in the first place. -/
def downSwap (T : V8 → V8 → V8 → ℂ) (v : Fin 2 → Fin 2 → Fin 3 → ℂ) := pairMatrix T downAntis downs (fun i j => neutralHiggs j i) fun i j => v j i

theorem down_is (T : V8 → V8 → V8 → ℂ) (v : Fin 2 → Fin 2 → Fin 3 → ℂ) : downMatrix T v = pairMatrix T downs downAntis neutralHiggs v := rfl

/-- The sign of a field under the step. -/
def stepSign (x : Fin 2 → V8) (p : Fin 2 × Fin 3) : ℂ := sgn (lq 0) (x p.1 + sh p.2)

theorem stepSign_cases (x : Fin 2 → V8) (p : Fin 2 × Fin 3) : stepSign x p = 1 ∨ stepSign x p = -1 := sgn_cases _ _

theorem lq_zero : lq 0 0 = 0 ∧ lq 0 1 = 0 ∧ lq 0 2 = 0 := ⟨rfl, rfl, rfl⟩

/-- **The relation**: for every coupling kept by the step from the anti-down quark to the electron, and all Higgs values. -/
theorem relation {T : V8 → V8 → V8 → ℂ} (K : KeptBy T (lq 0)) (v : Fin 2 → Fin 2 → Fin 3 → ℂ) :
    leptonMatrix T v = -(diagonal (stepSign downAntis) * downSwap T v * diagonal (stepSign antileps)) ∧
    downMatrix T v = -(diagonal (stepSign antileps) * leptonSwap T v * diagonal (stepSign downAntis)) := by
  obtain ⟨-, hD, hz, -, -⟩ := down_two
  have i1 : ∀ i, ip (lq 0) (downAntis i) = -4 := by decide
  have i2 : ∀ i, ip (lq 0) (antileps i) = -4 := by decide
  have i3 : ∀ i j, ip (lq 0) (neutralHiggs i j) = 0 := by decide
  constructor <;> ext ⟨i, a⟩ ⟨j, b⟩
  · have e := across_mass K (lq_small 0).1 lq_zero ⟨(hD i).1, (hD i).2.1⟩ (antileps_matter j) ⟨(hz j i).1, (hz j i).2.1⟩ (i1 i) (i2 j) (i3 j i) (v j i) a b
    rw [← (lq_moves i).1, ← (lq_moves j).2] at e
    rw [neg_apply, mul_diagonal, diagonal_mul]
    exact e.trans (by simp only [downSwap, pairMatrix, of_apply, stepSign]; ring)
  · have e := across_mass K (lq_small 0).1 lq_zero (antileps_matter i) ⟨(hD j).1, (hD j).2.1⟩ ⟨(hz i j).1, (hz i j).2.1⟩ (i2 i) (i1 j) (i3 i j) (v i j) a b
    rw [← (lq_moves i).2, ← (lq_moves j).1] at e
    rw [neg_apply, mul_diagonal, diagonal_mul]
    exact e.trans (by simp only [leptonSwap, pairMatrix, of_apply, stepSign]; ring)

/-- **`E₈`: the lepton matrix is the transposed matrix of the down quarks**, with a sign for each field. -/
theorem electron_is_down (v : Fin 2 → Fin 2 → Fin 3 → ℂ) :
    leptonMatrix coupling v = diagonal (stepSign downAntis) * (downMatrix coupling v)ᵀ * diagonal (stepSign antileps) := by
  have K : KeptBy coupling (lq 0) := fun x y z hx hy hz => coupling_kept.turn _ (lq_small 0).1 x y z hx hy hz
  obtain ⟨hd, hD, hz, -, -⟩ := down_two
  have e : downSwap coupling v = -(downMatrix coupling v)ᵀ := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [neg_apply, transpose_apply]
    simp only [downSwap, downMatrix, pairMatrix, massMatrix, of_apply]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [coupling_swap (copy (hd j).1 (hd j).2.1 b) (copy (hD i).1 (hD i).2.1 a) (copy (hz j i).1 (hz j i).2.1 c)]; ring
  rw [(relation K v).1, e, Matrix.mul_neg, Matrix.neg_mul, neg_neg]

/-! ## 3. The levels -/

/-- The squared masses with their multiplicities, as the characteristic polynomial of `M M†`. -/
def levels {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) : Polynomial ℂ := (M * Mᴴ).charpoly

section
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Changes of phase of the fields do not change the levels. -/
theorem levels_unitary {d e : n → ℂ} (hd : ∀ p, d p * star (d p) = 1) (he : ∀ p, e p * star (e p) = 1) (M : Matrix n n ℂ) : levels (diagonal d * M * diagonal e) = levels M := by
  have dd : (diagonal d)ᴴ * diagonal d = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]; exact congrArg _ (funext fun p => (mul_comm _ _).trans (hd p))
  have ee : diagonal e * (diagonal e)ᴴ = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]; exact congrArg _ (funext fun p => he p)
  have k : diagonal d * M * diagonal e * (diagonal d * M * diagonal e)ᴴ = diagonal d * (M * Mᴴ * (diagonal d)ᴴ) := by
    rw [conjTranspose_mul, conjTranspose_mul]
    calc _ = diagonal d * M * (diagonal e * (diagonal e)ᴴ) * (Mᴴ * (diagonal d)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [ee, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [levels, k, charpoly_mul_comm, Matrix.mul_assoc, dd, Matrix.mul_one, levels]

/-- Nor does exchanging the two sides. -/
theorem levels_transpose (M : Matrix n n ℂ) : levels Mᵀ = levels M := by
  have k : Mᵀ * Mᵀᴴ = (Mᴴ * M)ᵀ := by rw [transpose_mul]; rfl
  rw [levels, k, charpoly_transpose, charpoly_mul_comm, levels]

theorem levels_neg (M : Matrix n n ℂ) : levels (-M) = levels M := by rw [levels, levels, conjTranspose_neg, neg_mul_neg]

/-- A squared mass is a root. -/
theorem level_iff (M : Matrix n n ℂ) (μ : ℂ) : (∃ u : n → ℂ, u ≠ 0 ∧ (M * Mᴴ) *ᵥ u = μ • u) ↔ (levels M).IsRoot μ := by
  rw [Polynomial.IsRoot.def, levels, Matrix.eval_charpoly, ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  rw [sub_mulVec, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]
end

theorem sign_unit {d : ℂ} (h : d = 1 ∨ d = -1) : d * star d = 1 := by rcases h with rfl | rfl <;> norm_num

theorem step_levels (x y : Fin 2 → V8) (M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) : levels (diagonal (stepSign x) * M * diagonal (stepSign y)) = levels M :=
  levels_unitary (fun p => sign_unit (stepSign_cases x p)) (fun p => sign_unit (stepSign_cases y p)) M

/-- **The charged leptons have the masses of the down quarks**, for `E₈`'s coupling and all Higgs values. -/
theorem same_levels (v : Fin 2 → Fin 2 → Fin 3 → ℂ) : levels (leptonMatrix coupling v) = levels (downMatrix coupling v) := by
  rw [electron_is_down, step_levels, levels_transpose]

/-- **The leptons escape the rule of two equal masses too**: for some Higgs values none is massless and the squared levels include `1, φ², φ⁻²`. -/
theorem lepton_escapes : ∃ v, let M := leptonMatrix coupling v
    M.det ≠ 0 ∧ ∀ μ ∈ ({1, (Real.goldenRatio : ℂ) + 1, 2 - (Real.goldenRatio : ℂ)} : Set ℂ), ∃ u : Fin 2 × Fin 3 → ℂ, u ≠ 0 ∧ (M * Mᴴ) *ᵥ u = μ • u := by
  obtain ⟨v, h1, h2⟩ := down_escapes
  have nz : ∀ x : Fin 2 → V8, ∏ p, stepSign x p ≠ 0 := fun x => prod_ne_zero_iff.2 fun p _ => sgn_ne _ _
  refine ⟨v, ?_, fun μ hμ => ?_⟩
  · rw [electron_is_down, det_mul, det_mul, det_diagonal, det_diagonal, det_transpose]
    exact mul_ne_zero (mul_ne_zero (nz _) h1) (nz _)
  · rw [level_iff, same_levels, ← level_iff]; exact h2 μ hμ

/-! ## 4. The seven couplings -/

theorem KeptTen.by_step {T : V8 → V8 → V8 → ℂ} (K : KeptTen T) (c : Fin 3) : KeptBy T (lq c) := fun x y z hx hy hz => K.turn _ (lq_small c) x y z hx hy hz

/-- **With all seven numbers free the relation stays, the two places exchanged.** -/
theorem seven_slots {T : V8 → V8 → V8 → ℂ} (K : KeptTen T) (v : Fin 2 → Fin 2 → Fin 3 → ℂ) :
    levels (leptonMatrix T v) = levels (downSwap T v) ∧ levels (leptonSwap T v) = levels (downMatrix T v) := by
  obtain ⟨h1, h2⟩ := relation (KeptTen.by_step K 0) v
  rw [h1, h2, levels_neg, levels_neg, step_levels, step_levels]
  exact ⟨rfl, rfl⟩

/-- Which of the seven numbers stands in the block `i, j` of the down quarks: `16·16·10`, `16·10·16`, `10·16·16`, `10·10·1`. -/
def which : Fin 2 → Fin 2 → Fin 7 := ![![0, 1], ![2, 3]]

/-- A matrix with one number for each block. -/
def weighted (c : Fin 2 → Fin 2 → ℂ) (W : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ := of fun p q => c p.1 q.1 * W p q

/-- **The seven numbers in the matrices**: the down quarks have the number `c (which i j)` in the block `i, j`, and the leptons, transposed, `c (which j i)`. -/
theorem seven_blocks {T : V8 → V8 → V8 → ℂ} {c : Fin 7 → ℂ} (hc : ∀ x y z, Matter x → Matter y → Matter z → T x y z = ∑ k, c k * basis k x y z) (v : Fin 2 → Fin 2 → Fin 3 → ℂ) :
    downMatrix T v = weighted (fun i j => c (which i j)) (downMatrix coupling v) ∧ downSwap T v = -(weighted (fun i j => c (which j i)) (downMatrix coupling v))ᵀ := by
  obtain ⟨hd, hD, hz, -, -⟩ := down_two
  have k1 : ∀ i j a b, which i j ≠ 6 ∧ kind (downs i + sh a) = kind (topX (which i j)) ∧ kind (downAntis j + sh b) = kind (topY (which i j)) := by decide
  have k2 : ∀ i j a b, kind (downAntis i + sh a) = kind (topX (which i j)) ∧ kind (downs j + sh b) = kind (topY (which i j)) := by decide
  constructor <;> ext ⟨i, a⟩ ⟨j, b⟩
  · simp only [downMatrix, weighted, massMatrix, of_apply, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [hc _ _ _ (copy (hd i).1 (hd i).2.1 a) (copy (hD j).1 (hD j).2.1 b) (copy (hz i j).1 (hz i j).2.1 l), sum_on_kind c (k1 i j a b).1 (k1 i j a b).2]; ring
  · rw [neg_apply, transpose_apply]
    simp only [downSwap, downMatrix, pairMatrix, weighted, massMatrix, of_apply, mul_sum]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [hc _ _ _ (copy (hD i).1 (hD i).2.1 a) (copy (hd j).1 (hd j).2.1 b) (copy (hz j i).1 (hz j i).2.1 l), sum_on_kind c (k1 i j a b).1 (k2 i j a b),
      coupling_swap (copy (hd j).1 (hd j).2.1 b) (copy (hD i).1 (hD i).2.1 a) (copy (hz j i).1 (hz j i).2.1 l)]; ring

/-- The lepton levels in the seven numbers. -/
theorem lepton_weighted {T : V8 → V8 → V8 → ℂ} (K : KeptTen T) {c : Fin 7 → ℂ} (hc : ∀ x y z, Matter x → Matter y → Matter z → T x y z = ∑ k, c k * basis k x y z) (v : Fin 2 → Fin 2 → Fin 3 → ℂ) :
    leptonMatrix T v = diagonal (stepSign downAntis) * (weighted (fun i j => c (which j i)) (downMatrix coupling v))ᵀ * diagonal (stepSign antileps) := by
  rw [(relation (KeptTen.by_step K 0) v).1, (seven_blocks hc v).2, Matrix.mul_neg, Matrix.neg_mul, neg_neg]

/-- If one row of blocks has only its diagonal block, and that has no determinant, the matrix has none. -/
theorem det_row {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ} (i : Fin 2) (h : ∀ a q, q.1 ≠ i → M (i, a) q = 0) (h' : (of fun a b => M (i, a) (i, b)).det = 0) : M.det = 0 := by
  obtain ⟨u, hu, e⟩ := exists_vecMul_eq_zero_iff.2 h'
  refine exists_vecMul_eq_zero_iff.1 ⟨fun p => if p.1 = i then u p.2 else 0, fun q => hu (funext fun a => by simpa using congrFun q (i, a)), ?_⟩
  funext ⟨j, b⟩
  have s : ((fun p : Fin 2 × Fin 3 => if p.1 = i then u p.2 else 0) ᵥ* M) (j, b) = ∑ a, u a * M (i, a) (j, b) := by
    simp only [vecMul, dotProduct, Fintype.sum_prod_type]
    rw [sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]; simp
  rw [s]
  by_cases q : j = i
  · subst q; exact congrFun e b
  · simp [h _ (j, b) q]

/-- The diagonal blocks have no determinant: the rule of the families. -/
theorem block_det (v : Fin 2 → Fin 2 → Fin 3 → ℂ) (i : Fin 2) : (of fun a b => downMatrix coupling v (i, a) (i, b)).det = 0 := by
  obtain ⟨hd, hD, hz, -, -⟩ := down_two
  obtain ⟨m, h, -⟩ := one_pair_levels (ι := Fin 1) (Kept.family coupling_kept) (hd i).1 (hD i).1 (hd i).2.1 (hD i).2.1 (fun _ => (hz i i).1) (fun _ => (hz i i).2.1) fun _ => v i i
  rw [← h]; congr 1; ext a b; simp [higgsMatrix, downMatrix]

/-- Exchanging the two numbers beside the diagonal does not change the determinant. -/
theorem weighted_det (c : Fin 2 → Fin 2 → ℂ) {W : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ} (hW : ∀ i, (of fun a b => W (i, a) (i, b)).det = 0) :
    (weighted (fun i j => c j i) W).det = (weighted c W).det := by
  have other : ∀ (d : Fin 2 → Fin 2 → ℂ) (i : Fin 2), (∀ j, j ≠ i → d i j = 0) → (weighted d W).det = 0 := fun d i h => by
    refine det_row i (fun a q hq => by simp [weighted, h _ hq]) ?_
    rw [show (of fun a b => weighted d W (i, a) (i, b)) = d i i • of fun a b => W (i, a) (i, b) from by ext a b; simp [weighted], det_smul, hW, mul_zero]
  by_cases h1 : c 0 1 = 0
  · rw [other c 0 (by intro j hj; fin_cases j; exact absurd rfl hj; exact h1), other (fun i j => c j i) 1 (by intro j hj; fin_cases j; exact h1; exact absurd rfl hj)]
  by_cases h2 : c 1 0 = 0
  · rw [other c 1 (by intro j hj; fin_cases j; exact h2; exact absurd rfl hj), other (fun i j => c j i) 0 (by intro j hj; fin_cases j; exact absurd rfl hj; exact h2)]
  let p : Fin 2 × Fin 3 → ℂ := fun p => ![c 1 0, c 0 1] p.1
  have e : diagonal p * weighted c W = weighted (fun i j => c j i) W * diagonal p := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [diagonal_mul, mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [p, weighted] <;> ring
  have n : (diagonal p).det ≠ 0 := by
    rw [det_diagonal]; refine prod_ne_zero_iff.2 ?_
    rintro ⟨i, a⟩ -; fin_cases i
    · exact h2
    · exact h1
  have d := congrArg det e
  rw [det_mul, det_mul, mul_comm] at d
  exact (mul_right_cancel₀ n d).symm

/-- **The product of the six masses is the same for the charged leptons and the down quarks**, for all seven numbers and all Higgs values. -/
theorem product_stays {T : V8 → V8 → V8 → ℂ} (K : KeptTen T) (v : Fin 2 → Fin 2 → Fin 3 → ℂ) : ‖(leptonMatrix T v).det‖ = ‖(downMatrix T v).det‖ := by
  obtain ⟨c, hc, -⟩ := (seven_couplings T).1 K
  have u : ∀ x : Fin 2 → V8, ‖∏ p, stepSign x p‖ = 1 := fun x => by
    rw [norm_prod]; exact prod_eq_one fun p _ => by rcases stepSign_cases x p with h | h <;> rw [h] <;> simp
  rw [lepton_weighted K hc, det_mul, det_mul, det_diagonal, det_diagonal, det_transpose, norm_mul, norm_mul, u, u, one_mul, mul_one,
    weighted_det (fun i j => c (which i j)) (block_det v), ← (seven_blocks hc v).1]

/-- **When all the levels agree**: for all Higgs values exactly if the numbers of `16·10·16` and `10·16·16` have the same size. -/
theorem agree_iff {T : V8 → V8 → V8 → ℂ} (K : KeptTen T) {c : Fin 7 → ℂ} (hc : ∀ x y z, Matter x → Matter y → Matter z → T x y z = ∑ k, c k * basis k x y z) :
    (∀ v, levels (leptonMatrix T v) = levels (downMatrix T v)) ↔ ‖c 1‖ = ‖c 2‖ := by
  have l : ∀ v, levels (leptonMatrix T v) = levels (weighted (fun i j => c (which j i)) (downMatrix coupling v)) := fun v => by
    rw [lepton_weighted K hc, step_levels, levels_transpose]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := down_blocks ![![0, ![1, 0, 0]], ![0, 0]]
    have e := h v
    rw [l, (seven_blocks hc v).1, levels, levels] at e
    have t := congrArg (fun p : Polynomial ℂ => p.coeff (Fintype.card (Fin 2 × Fin 3) - 1)) e
    have tr : ∀ N : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ, N.charpoly.coeff (Fintype.card (Fin 2 × Fin 3) - 1) = -N.trace := fun N => by
      rw [trace_eq_neg_charpoly_coeff, neg_neg]
    simp only [tr, neg_inj] at t
    have q : ∀ d : Fin 2 → Fin 2 → ℂ, (weighted d (downMatrix coupling v) * (weighted d (downMatrix coupling v))ᴴ).trace = ((2 * ‖d 0 1‖ ^ 2 : ℝ) : ℂ) := fun d => by
      have en : ∀ p r, weighted d (downMatrix coupling v) p r * star (weighted d (downMatrix coupling v) p r) =
          (d p.1 r.1 * star (d p.1 r.1)) * (blocks ![![0, ![1, 0, 0]], ![0, 0]] p r * star (blocks ![![0, ![1, 0, 0]], ![0, 0]] p r)) := fun p r => by
        have s1 := sign_unit (fieldSign_cases (downs p.1) p.2); have s2 := sign_unit (fieldSign_cases (downAntis r.1) r.2)
        rw [weighted, of_apply, hv, mul_diagonal, diagonal_mul, star_mul', star_mul', star_mul']
        linear_combination (d p.1 r.1 * star (d p.1 r.1)) * (blocks ![![0, ![1, 0, 0]], ![0, 0]] p r * star (blocks ![![0, ![1, 0, 0]], ![0, 0]] p r)) *
          (fieldSign (downAntis r.1) r.2 * star (fieldSign (downAntis r.1) r.2) * s1 + s2)
      simp only [trace, diag_apply, mul_apply, conjTranspose_apply, en, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, blocks, of_apply]
      have w : d 0 1 * star (d 0 1) = ((‖d 0 1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [vol]
      rw [← Complex.star_def, w]; push_cast; ring
    rw [q, q] at t
    have t' : 2 * ‖c 2‖ ^ 2 = 2 * ‖c 1‖ ^ 2 := by exact_mod_cast t
    exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)).symm
  · intro h v
    rw [l, (seven_blocks hc v).1]
    obtain ⟨u, hu, e1, e2⟩ : ∃ u : ℂ, u * star u = 1 ∧ c 1 * star u = c 2 ∧ u * c 2 = c 1 := by
      by_cases z : c 2 = 0
      · have : c 1 = 0 := norm_eq_zero.1 (by rw [h, z, norm_zero])
        exact ⟨1, by simp, by simp [z, this], by simp [z, this]⟩
      · have n : ‖c 2‖ ≠ 0 := norm_ne_zero_iff.2 z
        have k : c 1 / c 2 * star (c 1 / c 2) = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div, h, div_self n]; norm_num
        refine ⟨c 1 / c 2, k, ?_, div_mul_cancel₀ _ z⟩
        calc c 1 * star (c 1 / c 2) = c 2 * (c 1 / c 2 * star (c 1 / c 2)) := by field_simp
          _ = c 2 := by rw [k, mul_one]
    have k : weighted (fun i j => c (which j i)) (downMatrix coupling v) =
        diagonal (fun p : Fin 2 × Fin 3 => ![1, u] p.1) * weighted (fun i j => c (which i j)) (downMatrix coupling v) * diagonal fun p : Fin 2 × Fin 3 => ![1, star u] p.1 := by
      ext ⟨i, a⟩ ⟨j, b⟩
      rw [mul_diagonal, diagonal_mul]
      fin_cases i <;> fin_cases j <;> simp only [weighted, of_apply, which, Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one, one_mul, mul_one]
      · rw [← e1]; ring
      · rw [← e2]; ring
      · linear_combination -(c 3 * downMatrix coupling v (1, a) (1, b)) * hu
    rw [k]
    refine levels_unitary ?_ ?_ _
    · rintro ⟨i, a⟩; fin_cases i
      · simp
      · exact hu
    · rintro ⟨i, a⟩; fin_cases i
      · simp
      · simpa [mul_comm] using hu

/-- **One field**: if the coupling is the same when its places go round, all levels agree, for all Higgs values. -/
theorem one_field {T : V8 → V8 → V8 → ℂ} (K : KeptTen T) (round : ∀ x y z, Matter x → Matter y → Matter z → T y z x = T x y z) (v : Fin 2 → Fin 2 → Fin 3 → ℂ) :
    levels (leptonMatrix T v) = levels (downMatrix T v) := by
  obtain ⟨c, hc, -⟩ := symmetric_three K round
  exact (agree_iff K (c := fun k => c (![0, 0, 0, 1, 1, 1, 2] k)) hc).2 rfl v

end RH.Leptons
