import Vendor.Whole.Dec31.CascadeBoxes.GaugeGroup
import Vendor.Whole.Jan01.Pauli.Warm

/-!
# The gauge group is read from a warm state

**In plain words.** Five places for quanta that exclude each other, three of one energy and two of another. Let them be warm, at any temperature, and look only at how full the places are. The turns of determinant one that leave this table alone are those of colour, the weak force and hypercharge. And hypercharge itself can be computed from the table, with no energy and no temperature known.

* `table`: how full the five places are, as a matrix. `two_levels`: by Fermi's law (`RH.Pauli.shy_filled`) it has two different entries exactly if the two energies differ.
* **`warm_group`**: the turns that keep it are `S(U(3) × U(2))` (`RH.CascadeBoxes.commutes_iff`).
* **`charge_from_warmth`**: with `C` the table less its mean, `6Y = (tr C²/tr C³) C`, at every temperature.

**What it teaches.** The heat hides the energies and not the symmetry: warming changes how full the places are, and never which turns keep them.

**What it is not.** That there are three places of one energy and two of another is put in. `commutes_iff` says the same of hypercharge itself; new is that a state of any temperature shows it.

Lead: `BeforeProjection.ThermalGauge` of github.com/emad-ii/physics, branch `challenge/cascade`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WeakMasses

open Matrix RH.CascadeBoxes RH.Pauli

/-- The energies: `x` for the three, `y` for the two. -/
def levels (x y : ℝ) : Five → ℝ := Sum.elim (fun _ => x) fun _ => y

theorem bounded (x y β : ℝ) : (shy (levels x y)).Bounded β := by
  have : Finite (shy (levels x y)).Level := inferInstanceAs (Finite (Finset Five))
  exact Summable.of_finite

/-- **How full the five places are** at the temperature `1/β`. -/
def table (x y β : ℝ) : Matrix Five Five ℂ := diagonal fun i => ((filled β (bounded x y β) i : ℝ) : ℂ)

theorem table_eq (x y β : ℝ) : table x y β = diagonal (Sum.elim (fun _ => ((RH.RadiationEntropy.fermi (β * x) : ℝ) : ℂ)) fun _ => ((RH.RadiationEntropy.fermi (β * y) : ℝ) : ℂ)) := by
  rw [table]; congr 1; funext i
  rw [shy_filled]; rcases i with i | i <;> rfl

theorem two_levels {x y β : ℝ} (hβ : β ≠ 0) (h : x ≠ y) : RH.RadiationEntropy.fermi (β * x) ≠ RH.RadiationEntropy.fermi (β * y) := by
  intro e
  simp only [RH.RadiationEntropy.fermi] at e
  have p1 := Real.exp_pos (β * x)
  have p2 := Real.exp_pos (β * y)
  have : Real.exp (β * x) = Real.exp (β * y) := by
    have := congrArg (fun z => z⁻¹) e
    simpa using this
  exact h (mul_left_cancel₀ hβ (Real.exp_injective this))

/-- Commuting with a table of two values is commuting with hypercharge. -/
theorem two_values {a b : ℂ} (h : a ≠ b) (M : Matrix Five Five ℂ) : M * diagonal (Sum.elim (fun _ => a) fun _ => b) = diagonal (Sum.elim (fun _ => a) fun _ => b) * M ↔ M * hyperM = hyperM * M := by
  have hs : (b - a) ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have e : (diagonal (Sum.elim (fun _ => a) fun _ => b) : Matrix Five Five ℂ) = (6 / 5 * (b - a)) • hyperM + (a + 2 / 5 * (b - a)) • 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [hyperM, diagonal_apply, Matrix.one_apply] <;> split_ifs <;> ring
  rw [e, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  constructor
  · intro k
    exact smul_right_injective _ (mul_ne_zero (by norm_num) hs) (add_right_cancel k)
  · intro k; rw [k]

/-- **The turns that keep the warm state are the gauge group of the Standard Model**, at every temperature. -/
theorem warm_group {x y β : ℝ} (hβ : β ≠ 0) (h : x ≠ y) (M : Matrix Five Five ℂ) : (M ∈ specialUnitaryGroup Five ℂ ∧ M * table x y β = table x y β * M) ↔
    ∃ A ∈ unitaryGroup (Fin 3) ℂ, ∃ B ∈ unitaryGroup (Fin 2) ℂ, A.det * B.det = 1 ∧ M = fromBlocks A 0 0 B := by
  rw [table_eq, two_values (by exact_mod_cast two_levels hβ h)]
  convert commutes_iff M

/-- **Hypercharge from the warm state alone**: `6Y = (tr C²/tr C³) C`, `C` the table less its mean. -/
theorem charge_from_warmth {x y β : ℝ} (hβ : β ≠ 0) (h : x ≠ y) :
    let C := table x y β - ((table x y β).trace / 5) • (1 : Matrix Five Five ℂ)
    (C ^ 3).trace ≠ 0 ∧ (6 : ℂ) • hyperM = ((C ^ 2).trace / (C ^ 3).trace) • C := by
  have hs : ((RH.RadiationEntropy.fermi (β * y) : ℝ) : ℂ) - ((RH.RadiationEntropy.fermi (β * x) : ℝ) : ℂ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (two_levels hβ h).symm)
  intro C
  generalize hd : ((RH.RadiationEntropy.fermi (β * y) : ℝ) : ℂ) - ((RH.RadiationEntropy.fermi (β * x) : ℝ) : ℂ) = d at hs
  have e : C = diagonal (Sum.elim (fun _ => -(2 / 5) * d) fun _ => 3 / 5 * d) := by
    have t : (table x y β).trace = 3 * ((RH.RadiationEntropy.fermi (β * x) : ℝ) : ℂ) + 2 * ((RH.RadiationEntropy.fermi (β * y) : ℝ) : ℂ) := by
      rw [table_eq, trace_diagonal, Fintype.sum_sum_type]; simp
    show table x y β - ((table x y β).trace / 5) • (1 : Matrix Five Five ℂ) = _
    rw [t, table_eq, ← hd]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [diagonal_apply, Matrix.one_apply] <;> split_ifs <;> ring
  have t2 : (C ^ 2).trace = 6 / 5 * d ^ 2 := by rw [e, diagonal_pow, trace_diagonal, Fintype.sum_sum_type]; simp; ring
  have t3 : (C ^ 3).trace = 6 / 25 * d ^ 3 := by rw [e, diagonal_pow, trace_diagonal, Fintype.sum_sum_type]; simp; ring
  refine ⟨by rw [t3]; exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hs), ?_⟩
  rw [t2, t3, e]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [hyperM, diagonal_apply] <;> split_ifs <;> field_simp <;> norm_num

end RH.WeakMasses
