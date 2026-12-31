import Vendor.Whole.Dec31.FamilyCoupling.Masses
import Vendor.Whole.Dec30.MassRule.TurnHand
import Vendor.Whole.Dec14.Jitterbug.Jitterbug

/-!
# `E₈`'s coupling is the rotation part of a turn, and the fair part is what can make three different masses

Tom, 2026-12-31: "search the tree for what breaks the family symmetry"; "Prove the join".

`Masses.lean` gives the squared masses `0, m², m²` for the three families of `E₈`. `RH.TurnHand` has three waves with the levels `2f, −f + Ω, −f − Ω`: a fair part `f` and a rotation about the time axis at the rate `Ω` (`every_turn`, `mass_is_rate`).
With `f = 0` the squares are `0, Ω², Ω²`. This file proves that the two are one matrix.

**What the tree had**, used by name: `massMatrix`, `sgn`, `sh` (`Masses.lean`); `turn`, `restE`, `wave`, `rest_energies` (`RH.TurnCost`); `spinL`, `muOf`, `every_turn`, `mass_is_rate`, `crystal_no_mass`, `third_turn` (`RH.TurnHand`);
the jitterbug's third of a turn about `(1, 1, 1)`, `RH.Jitterbug.cyc`; the twelve contacts, `RH.ColourStack.twelve_neighbours`; Mathlib's `crossProduct`. Koide's rule in the form used here, and that it means equal shares for the common part and the wave, is in
the tree's note `koide_internet.md` (Brannen's form, `Q = 1/3 + ρ²/6`, with `ρ a = 2 |μ|`); that the contacts give it is item 1 of `2026-12-30_derivation_chain_reading.md`. Both are only put into Lean here.

* `vol v`: the matrix `ε_abc v_c`, the cross product with `v` (`vol_cross`). **`massMatrix_vol`**: the mass matrix of `E₈`'s coupling is `± s · vol v` up to signs of the fields, for all Higgs values `v`.
* **`vol_is_turn`**: with the same real value `t` in the three families, `i · vol` is the turn with the weight `it`, and so `vol_is_spin`: the rotation of the colours at the rate `−√3 t`, with no fair part.
* **`vol_makes_cyc`**: a third of a turn of `E₈`'s matrix is the jitterbug's `cyc`, taken backwards: the rotation that folds the cuboctahedron is the one `E₈` gives the families.
* **`e8_square`**: so the squared mass matrix of `E₈`'s coupling is `|s|²` times the square of that rotation, up to signs of the fields.
* **`turn_is_vol_iff`**: a turn is `i · vol v` for some `v` exactly when its fair part is zero. `E₈`'s coupling cannot make a fair part, with any Higgs values.
* **`three_masses_iff`**: with a fair part `f` beside the rotation the three squared levels are all different exactly when `f ≠ 0`, `Ω ≠ 0`, `Ω² ≠ f²` and `Ω² ≠ 9 f²`. `none_massless_iff`: none is zero exactly when `f ≠ 0` and `Ω² ≠ f²`.
* **`koide_iff`**: let the levels, with a common part `a` added, be the square roots of the masses. Koide's `∑ m = ⅔ (∑ √m)²` holds exactly when `a² = 2 |μ|²`; `same_size`: exactly when the common part `a · 1` and the turn have the same size as matrices.
* **`koide_of_contacts`**: put in that `a²` is the share of the twelve contacts that stay in the layer and `|μ|²` the share that go up. Then Koide's rule holds, for every phase of `μ`.

**What it teaches.** An antisymmetric matrix is a rotation, and `E₈` gives the families nothing else. The other part of a turn is symmetric. The stacking allows only that one (`crystal_no_mass`), and the coupling of `E₈` only the rotation; for three different masses both are needed.

**Triviality check.** `vol_is_turn` is that `i ε_abc` with equal `v` is a circulant matrix, and `turn_is_vol_iff` that `i` times an antisymmetric matrix is antisymmetric. `three_masses_iff` compares three squares. `koide_iff` is a known form of Koide's rule. The content is `massMatrix_vol`: the signs of the roots of `E₈` leave no
other matrix.

**What is not here.** A reason for the shares of `koide_of_contacts`, which are put in: `a + turn μ` with these sizes is no step that keeps the total chance, since its levels are not of size one. The phase of `μ`, which divides it between `f` and `Ω`, and the scale. **A reading, not a theorem:** that the three colour waves of `RH.TurnCost` are the three families. Any three numbers are levels of this form with some `a, f, Ω`, so three masses alone do not test it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FamilyCoupling

open Finset Matrix Complex RH.GluedGenus RH.ThesisCh8 RH.TurnCost RH.TurnHand

/-- The volume with one place filled: `ε_abc v_c`. -/
def vol (v : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![0, v 2, -v 1; -v 2, 0, v 0; v 1, -v 0, 0]

/-- It is the cross product with `v`. -/
theorem vol_cross (v u : Fin 3 → ℂ) : vol v *ᵥ u = crossProduct u v := by
  ext i
  fin_cases i <;> simp [vol, cross_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-! ### The signs of `E₈` are signs of the fields -/

/-- The signs of the first field. -/
def leftSign (y : V8) : Fin 3 → ℂ := ![1, sgn (sh 1) y, -sgn (sh 2) y]

/-- The signs of the second field. -/
def rightSign (x : V8) : Fin 3 → ℂ := ![-1, sgn x (sh 1), -sgn x (sh 2)]

theorem leftSign_sq (y : V8) (a : Fin 3) : leftSign y a * leftSign y a = 1 := by
  fin_cases a <;> simp [leftSign, sgn_sq]

theorem rightSign_sq (x : V8) (a : Fin 3) : rightSign x a * rightSign x a = 1 := by
  fin_cases a <;> simp [rightSign, sgn_sq]

theorem sgn_star (x y : V8) : star (sgn x y) = sgn x y := by
  rcases sgn_cases x y with h | h <;> rw [h] <;> simp

theorem leftSign_star (y : V8) (a : Fin 3) : star (leftSign y a) = leftSign y a := by
  fin_cases a <;> simp [leftSign, sgn_star]

theorem rightSign_star (x : V8) (a : Fin 3) : star (rightSign x a) = rightSign x a := by
  fin_cases a <;> simp [rightSign, sgn_star]

theorem sgn_sh : sgn (sh 1) (sh 2) = -1 ∧ sgn (sh 2) (sh 1) = 1 := by
  constructor
  · rw [sgn, show form (sh 1) (sh 2) / 16 = 1 by decide]; norm_num
  · rw [sgn, show form (sh 2) (sh 1) / 16 = 0 by decide]; norm_num

/-- **`E₈`'s coupling is the volume form of the families**, up to one number and signs of the fields. -/
theorem massMatrix_vol {T : V8 → V8 → V8 → ℂ} {s : ℂ} (hT : ∀ x y z, Matter x → Matter y → Matter z → T x y z = s * coupling x y z) {x y z : V8} (hx : Matter x) (hy : Matter y) (hz : Matter z) (fx : fam 0 x) (fy : fam 0 y) (fz : fam 0 z)
    (hs : x + y + z + sh 1 + sh 2 = 0) (v : Fin 3 → ℂ) :
    massMatrix T x y z v = (s * sgn x y) • (diagonal (leftSign y) * vol v * diagonal (rightSign x)) := by
  have z0 : ∀ w : V8, w + sh 0 = w := fun w => add_zero w
  have l1 := lat_sh 1; have l2 := lat_sh 2
  have X := hx.lat; have Y := hy.lat
  rw [massMatrix_eq hT hx hy hz fx fy fz hs v]
  simp only [z0, sgn_add_left X l1 (lat_add Y l2), sgn_add_left X l2 (lat_add Y l1), sgn_add_left X l1 Y, sgn_add_left X l2 Y, sgn_add_right X Y l1, sgn_add_right X Y l2, sgn_add_right l1 Y l2, sgn_add_right l2 Y l1, sgn_sh.1, sgn_sh.2]
  ext a b
  rw [Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> simp [vol, leftSign, rightSign] <;> ring

/-! ### Equal Higgs values: the rotation about the time axis -/

/-- **With the same value in each family, `i` times the volume form is the turn with the weight `it`.** -/
theorem vol_is_turn (t : ℝ) : I • vol (fun _ => (t : ℂ)) = turn (I * t) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [vol, turn]

/-- **It is the rotation of the colours about the time axis, at the rate `−√3 t`**, and has no fair part. -/
theorem vol_is_spin (t : ℝ) : I • vol (fun _ => (t : ℂ)) = ((-(√3 * t) : ℝ) : ℂ) • spinL := by
  have r : (I * (t : ℂ)).re = 0 := by simp
  have i : (I * (t : ℂ)).im = t := by simp
  have z : turn 0 = 0 := by ext a b; simp [turn]
  rw [vol_is_turn, every_turn, r, i, ofReal_zero, z, zero_add]

/-- **A third of a turn of `E₈`'s matrix is the jitterbug's `cyc` taken backwards**, the turn by `120°` about `(1, 1, 1)`. -/
theorem vol_makes_cyc : NormedSpace.exp ((2 * Real.pi / 3 : ℝ) • vol fun _ => ((1 / √3 : ℝ) : ℂ)) = (RH.Jitterbug.cyc.map ofReal)ᵀ := by
  have h := vol_is_spin (1 / √3)
  rw [mul_one_div_cancel (by positivity : (√3 : ℝ) ≠ 0)] at h
  have k : (2 * Real.pi / 3 : ℝ) • vol (fun _ => ((1 / √3 : ℝ) : ℂ)) = ((2 * Real.pi / 3 : ℝ) * I : ℂ) • spinL := by
    have e : vol (fun _ => ((1 / √3 : ℝ) : ℂ)) = I • spinL := by
      calc _ = -(I • I • vol fun _ => ((1 / √3 : ℝ) : ℂ)) := by rw [smul_smul, I_mul_I, neg_one_smul, neg_neg]
        _ = _ := by rw [h]; simp
    rw [e, mul_smul]; rfl
  rw [k, third_turn]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [carry, RH.Jitterbug.cyc]

theorem vol_star (t : ℝ) : (vol fun _ => (t : ℂ))ᴴ = -vol fun _ => (t : ℂ) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [vol, conjTranspose_apply]

/-- **The squared masses of `E₈` are the square of the rotation**, up to signs of the fields. -/
theorem e8_square {T : V8 → V8 → V8 → ℂ} {s : ℂ} (hT : ∀ x y z, Matter x → Matter y → Matter z → T x y z = s * coupling x y z) {x y z : V8} (hx : Matter x) (hy : Matter y) (hz : Matter z) (fx : fam 0 x) (fy : fam 0 y) (fz : fam 0 z)
    (hs : x + y + z + sh 1 + sh 2 = 0) (t : ℝ) :
    let M := massMatrix T x y z fun _ => (t : ℂ)
    let R := ((-(√3 * t) : ℝ) : ℂ) • spinL
    M * Mᴴ = (s * star s) • (diagonal (leftSign y) * (R * R) * diagonal (leftSign y)) := by
  intro M R
  have hR : R * R = -(vol (fun _ => (t : ℂ)) * vol fun _ => (t : ℂ)) := by
    rw [show R = I • vol (fun _ => (t : ℂ)) from (vol_is_spin t).symm, smul_mul_smul_comm, I_mul_I, neg_one_smul]
  have dl : (diagonal (leftSign y))ᴴ = diagonal (leftSign y) := by
    rw [diagonal_conjTranspose]; congr 1; funext a; exact leftSign_star y a
  have dr : (diagonal (rightSign x))ᴴ = diagonal (rightSign x) := by
    rw [diagonal_conjTranspose]; congr 1; funext a; exact rightSign_star x a
  have rr : diagonal (rightSign x) * diagonal (rightSign x) = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext a; exact rightSign_sq x a
  have k : s * sgn x y * star (s * sgn x y) = s * star s := by
    rw [star_mul', sgn_star]; linear_combination s * star s * sgn_sq x y
  rw [show M = _ from massMatrix_vol hT hx hy hz fx fy fz hs _, conjTranspose_smul, smul_mul_smul_comm, k, conjTranspose_mul, conjTranspose_mul, dl, dr, vol_star, hR]
  congr 1
  calc _ = diagonal (leftSign y) * vol (fun _ => (t : ℂ)) * (diagonal (rightSign x) * diagonal (rightSign x)) * (-vol (fun _ => (t : ℂ)) * diagonal (leftSign y)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [rr]; simp only [Matrix.mul_one, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]

/-- **`E₈`'s coupling makes no fair part**: a turn is `i` times a volume form exactly when the real part of its weight is zero. -/
theorem turn_is_vol_iff (μ : ℂ) : (∃ v, turn μ = I • vol v) ↔ μ.re = 0 := by
  constructor
  · rintro ⟨v, h⟩
    have h1 : μ = I * v 2 := by simpa [turn, vol] using congrFun (congrFun h 0) 1
    have h2 : (starRingEnd ℂ) μ = -(I * v 2) := by simpa [turn, vol] using congrFun (congrFun h 1) 0
    have h3 := Complex.add_conj μ
    rw [h2, h1, add_neg_cancel, ← h1] at h3
    have h4 : 2 * μ.re = 0 := by exact_mod_cast h3.symm
    linarith
  · intro h
    refine ⟨fun _ => (μ.im : ℂ), ?_⟩
    rw [vol_is_turn]
    congr 1
    apply Complex.ext <;> simp [h]

/-! ### What the fair part adds -/

/-- `E₈`'s rotation with a fair part beside it is the turn `muOf f Ω`, at the rate `Ω = −√3 t`. -/
theorem fair_beside_vol (f t : ℝ) : turn (f : ℂ) + I • vol (fun _ => (t : ℂ)) = turn (muOf f (-(√3 * t))) := by
  have h : √3 * (√3 * t / √3) = √3 * t := mul_div_cancel₀ _ (by positivity)
  have e := every_turn (muOf f (-(√3 * t)))
  rw [vol_is_spin, e]
  congr 3
  simp only [muOf]
  rw [neg_div, neg_neg, h]

/-- **When the three squared levels are all different.** -/
theorem three_masses_iff (f Ω : ℝ) :
    let E := restE (muOf f Ω)
    (E 0 ^ 2 ≠ E 1 ^ 2 ∧ E 1 ^ 2 ≠ E 2 ^ 2 ∧ E 0 ^ 2 ≠ E 2 ^ 2) ↔ f ≠ 0 ∧ Ω ≠ 0 ∧ Ω ^ 2 ≠ f ^ 2 ∧ Ω ^ 2 ≠ 9 * f ^ 2 := by
  intro E
  obtain ⟨e1, e2, e0⟩ := mass_is_rate f Ω
  simp only [E, e0, e1, e2]
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
    · rintro rfl; exact b (by ring)
    · rintro rfl; exact b (by ring)
    · rcases mul_eq_zero.1 (show (Ω - f) * (Ω + f) = 0 by linear_combination h) with k | k
      · exact c (by linear_combination (-(3 * f + Ω)) * k)
      · exact a (by linear_combination (3 * f - Ω) * k)
    · rcases mul_eq_zero.1 (show (Ω - 3 * f) * (Ω + 3 * f) = 0 by linear_combination h) with k | k
      · exact a (by linear_combination (-(f + Ω)) * k)
      · exact c (by linear_combination (f - Ω) * k)
  · rintro ⟨a, b, c, d⟩
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rcases mul_eq_zero.1 (show (3 * f - Ω) * (f + Ω) = 0 by linear_combination h) with k | k
      · exact d (by linear_combination (-(3 * f + Ω)) * k)
      · exact c (by linear_combination (Ω - f) * k)
    · rcases mul_eq_zero.1 (show f * Ω = 0 by linear_combination (-1 / 4) * h) with k | k
      · exact a k
      · exact b k
    · rcases mul_eq_zero.1 (show (3 * f + Ω) * (f - Ω) = 0 by linear_combination h) with k | k
      · exact d (by linear_combination (Ω - 3 * f) * k)
      · exact c (by linear_combination (-(f + Ω)) * k)

/-- When no level is zero. -/
theorem none_massless_iff (f Ω : ℝ) : (restE (muOf f Ω) 0 ≠ 0 ∧ restE (muOf f Ω) 1 ≠ 0 ∧ restE (muOf f Ω) 2 ≠ 0) ↔ f ≠ 0 ∧ Ω ^ 2 ≠ f ^ 2 := by
  obtain ⟨e1, e2, e0⟩ := mass_is_rate f Ω
  rw [e0, e1, e2]
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨fun h => a (by rw [h]; ring), fun h => ?_⟩
    rcases mul_eq_zero.1 (show (-f + Ω) * (-f - Ω) = 0 by linear_combination -h) with k | k
    · exact b k
    · exact c k
  · rintro ⟨a, b⟩
    refine ⟨mul_ne_zero two_ne_zero a, fun h => b ?_, fun h => b ?_⟩
    · linear_combination (Ω + f) * h
    · linear_combination (f - Ω) * h

/-! ### Koide's rule -/

/-- **Koide's rule for the levels as square roots of masses**, with the common part `a`. -/
theorem koide_iff (a : ℝ) (μ : ℂ) :
    ∑ j : Fin 3, (a + restE μ j) ^ 2 = 2 / 3 * (∑ j : Fin 3, (a + restE μ j)) ^ 2 ↔ a ^ 2 = 2 * normSq μ := by
  have h := sq3
  have k : ∑ j : Fin 3, (a + restE μ j) ^ 2 - 2 / 3 * (∑ j : Fin 3, (a + restE μ j)) ^ 2 = -3 * (a ^ 2 - 2 * normSq μ) := by
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, restE_zero, restE_one, restE_two, normSq_apply]
    linear_combination 2 * μ.im ^ 2 * h
  constructor <;> intro e
  · linarith
  · linarith

/-- **It says that the common part and the turn have the same size**: the traces of their squares agree. -/
theorem same_size (a : ℝ) (μ : ℂ) : (((a : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * ((a : ℂ) • 1)ᴴ).trace = (turn μ * (turn μ)ᴴ).trace ↔ a ^ 2 = 2 * normSq μ := by
  have l : (((a : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * ((a : ℂ) • 1)ᴴ).trace = ((3 * a ^ 2 : ℝ) : ℂ) := by
    simp [conjTranspose_smul]; ring
  have r : (turn μ * (turn μ)ᴴ).trace = ((6 * normSq μ : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.mul_conj]
    simp [trace_fin_three, mul_apply, Fin.sum_univ_three, turn]; ring
  rw [l, r, ofReal_inj]
  constructor <;> intro e <;> linarith

/-- **Koide's rule from the contacts of the crystal**: `a²` the share of the twelve that stay in the layer, `|μ|²` the share that go up, any phase. -/
theorem koide_of_contacts {a : ℝ} {μ : ℂ} (ha : a ^ 2 = (RH.ColourStack.steps.filter fun x => RH.ColourStack.height x = 0).card / RH.ColourStack.steps.card)
    (hμ : normSq μ = (RH.ColourStack.steps.filter fun x => RH.ColourStack.height x = 1).card / RH.ColourStack.steps.card) :
    ∑ j : Fin 3, (a + restE μ j) ^ 2 = 2 / 3 * (∑ j : Fin 3, (a + restE μ j)) ^ 2 := by
  obtain ⟨h, -, h0, -, h1, -⟩ := RH.ColourStack.twelve_neighbours
  rw [koide_iff, ha, hμ, h, h0, h1]; norm_num

end RH.FamilyCoupling
