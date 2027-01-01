import Mathlib

/-!
# The third law: no finite number of contacts reaches zero

Tom, 2026-12-31: "do all of it". The box is from Emad Mostaque's CASCADE (`Consequences.finiteWarm`: one mode, mixed with warm ones, keeps a positive occupation). Here a system of any finite size meets warm bodies one after another, and each contact is any unitary evolution of the two together.

**In plain words.** Zero temperature means that some level is empty. A contact can only move the weights about; it cannot empty a level that a warm body keeps filled. So after any number of contacts every level has a positive weight, and the weight falls at each contact at most by a factor that is fixed by the warm body.

* `meet`: the system after a contact: `ρ ↦ tr_B (U (ρ ⊗ b) U†)`.
* **`meet_ge`**: if every weight of the system is at least `c` and every weight of the body at least `d`, then after the contact every weight is at least `(size of the body) · d · c`.
* `Body`, `run`: a body with its state, and the system after a list of contacts. **`third_law`**: a system with no empty level has none after any list of contacts with bodies that have none, and the least weight is at least the product of the factors.
* `thermal_body`: a body at a positive temperature is such a body. **`never_cold`**: no state with an empty level, a pure state for one, is reached.
-/

set_option autoImplicit false

open Matrix

open scoped ComplexOrder MatrixOrder Kronecker

noncomputable section

namespace RH.CascadeBoxes

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The state of the system alone. -/
def trB (M : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ := fun i j => ∑ k, M (i, k) (j, k)

/-- Every weight of `ρ` is at least `c`. -/
def AtLeast (c : ℝ) (ρ : Matrix m m ℂ) : Prop := (ρ - (c : ℂ) • (1 : Matrix m m ℂ)).PosSemidef

theorem trB_posSemidef {M : Matrix (m × n) (m × n) ℂ} (h : M.PosSemidef) : (trB M).PosSemidef := by
  have e : trB M = ∑ k, M.submatrix (fun i => (i, k)) fun i => (i, k) := by
    ext i j; simp [trB, Matrix.sum_apply]
  rw [e]
  exact Matrix.posSemidef_sum _ fun k _ => h.submatrix _

theorem trB_sub (M K : Matrix (m × n) (m × n) ℂ) : trB (M - K) = trB M - trB K := by
  ext i j; simp [trB, Finset.sum_sub_distrib]

theorem trB_one (c : ℂ) : trB (c • (1 : Matrix (m × n) (m × n) ℂ)) = ((Fintype.card n : ℂ) * c) • (1 : Matrix m m ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [trB, Matrix.one_apply, h]

/-- **A contact**: the system and the body evolve together by `U`, and the body leaves. -/
def meet (U : Matrix.unitaryGroup (m × n) ℂ) (b : Matrix n n ℂ) (ρ : Matrix m m ℂ) : Matrix m m ℂ :=
  trB ((U : Matrix (m × n) (m × n) ℂ) * (ρ ⊗ₖ b) * (U : Matrix (m × n) (m × n) ℂ)ᴴ)

theorem AtLeast.posSemidef {c : ℝ} (hc : 0 ≤ c) {ρ : Matrix m m ℂ} (h : AtLeast c ρ) : ρ.PosSemidef := by
  have h1 : ((c : ℂ) • (1 : Matrix m m ℂ)).PosSemidef := Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 hc)
  have := Matrix.PosSemidef.add h h1
  rwa [sub_add_cancel] at this

/-- The two together. -/
theorem atLeast_kronecker {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) {ρ : Matrix m m ℂ} {b : Matrix n n ℂ} (hρ : AtLeast c ρ) (hb : AtLeast d b) : AtLeast (c * d) (ρ ⊗ₖ b) := by
  have h1 := hρ.kronecker (hb.posSemidef hd)
  have h2 := (Matrix.PosSemidef.one (n := m) (R := ℂ)).smul (Complex.zero_le_real.2 hc) |>.kronecker hb
  have h3 := Matrix.PosSemidef.add h1 h2
  suffices e : ρ ⊗ₖ b - ((c * d : ℝ) : ℂ) • (1 : Matrix (m × n) (m × n) ℂ) = (ρ - (c : ℂ) • (1 : Matrix m m ℂ)) ⊗ₖ b + ((c : ℂ) • (1 : Matrix m m ℂ)) ⊗ₖ (b - (d : ℂ) • (1 : Matrix n n ℂ)) by
    rw [AtLeast, e]; exact h3
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : i = j <;> by_cases h' : k = l <;> simp [h, h'] <;> ring

/-- **A contact lowers the least weight at most by a factor fixed by the body.** -/
theorem meet_ge {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (U : Matrix.unitaryGroup (m × n) ℂ) {ρ : Matrix m m ℂ} {b : Matrix n n ℂ} (hρ : AtLeast c ρ) (hb : AtLeast d b) :
    AtLeast (Fintype.card n * d * c) (meet U b ρ) := by
  have h1 := (atLeast_kronecker hc hd hρ hb).mul_mul_conjTranspose_same (U : Matrix (m × n) (m × n) ℂ)
  have hU : (U : Matrix (m × n) (m × n) ℂ) * (U : Matrix (m × n) (m × n) ℂ)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 U.2
  rw [mul_sub, sub_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul, hU] at h1
  have h2 := trB_posSemidef h1
  rw [trB_sub, trB_one] at h2
  rw [AtLeast, meet]
  convert h2 using 3
  push_cast; ring

/-! ## Any number of contacts -/

/-- A warm body with the evolution of the contact: its size, its state, no weight below `d > 0`. -/
structure Body (m : Type*) [Fintype m] [DecidableEq m] where
  size : ℕ
  state : Matrix (Fin size) (Fin size) ℂ
  evo : Matrix.unitaryGroup (m × Fin size) ℂ
  d : ℝ
  pos : 0 < d
  warm : AtLeast d state
  ne : 0 < size

/-- The system after the contacts of a list. -/
def run : List (Body m) → Matrix m m ℂ → Matrix m m ℂ
  | [], ρ => ρ
  | B :: l, ρ => run l (meet B.evo B.state ρ)

/-- The factor of the list. -/
def factor : List (Body m) → ℝ
  | [] => 1
  | B :: l => B.size * B.d * factor l

theorem factor_pos : ∀ l : List (Body m), 0 < factor l
  | [] => one_pos
  | B :: l => by
    have := B.pos; have := factor_pos l; have : (0 : ℝ) < B.size := Nat.cast_pos.2 B.ne
    rw [factor]; positivity

/-- **The third law.** If no weight of the system is below `c > 0`, then after any finite list of contacts with warm bodies none is below `c` times the product of the factors of the bodies. -/
theorem third_law {c : ℝ} (hc : 0 < c) : ∀ (l : List (Body m)) {ρ : Matrix m m ℂ}, AtLeast c ρ → AtLeast (factor l * c) (run l ρ) := by
  intro l
  induction l generalizing c with
  | nil => intro ρ h; rwa [factor, one_mul]
  | cons B l ih =>
    intro ρ h
    have h1 := meet_ge hc.le B.pos.le B.evo h B.warm
    rw [Fintype.card_fin] at h1
    have : (0 : ℝ) < B.size := Nat.cast_pos.2 B.ne
    have := B.pos
    have h2 := ih (c := B.size * B.d * c) (by positivity) h1
    rw [factor, run]
    convert h2 using 1; ring

/-- The weight of the unit vector `v`. -/
theorem AtLeast.weight {c : ℝ} {ρ : Matrix m m ℂ} (h : AtLeast c ρ) (v : m → ℂ) : c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (ρ *ᵥ v)).re := by
  have h1 := (Complex.nonneg_iff.1 (h.dotProduct_mulVec_nonneg v)).1
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at h1
  linarith

/-- **Zero is never reached**: after any finite list of contacts no level is empty. -/
theorem never_cold {c : ℝ} (hc : 0 < c) (l : List (Body m)) {ρ : Matrix m m ℂ} (h : AtLeast c ρ) {v : m → ℂ} (hv : v ≠ 0) : star v ⬝ᵥ (run l ρ *ᵥ v) ≠ 0 := fun h0 => by
  have h1 := (third_law hc l h).weight v
  rw [h0, Complex.zero_re] at h1
  have h2 : 0 < (star v ⬝ᵥ v).re := by
    have := Matrix.dotProduct_star_self_pos_iff.2 (star_ne_zero.2 hv)
    rw [star_star] at this
    rw [dotProduct_comm]; exact (Complex.pos_iff.1 this).1
  have := mul_pos (mul_pos (factor_pos l) hc) h2
  linarith

/-- The thermal state of the energies `E`. -/
def thermal (E : n → ℝ) (β : ℝ) : Matrix n n ℂ := Matrix.diagonal fun i => ((Real.exp (-(β * E i)) / ∑ j, Real.exp (-(β * E j)) : ℝ) : ℂ)

/-- **A body at a finite inverse temperature is warm**: every weight is at least `e^{−βM}/Z` with `M` the largest value of `E`, for `β ≥ 0`. -/
theorem thermal_warm [Nonempty n] (E : n → ℝ) {β M : ℝ} (hβ : 0 ≤ β) (hM : ∀ i, E i ≤ M) : 0 < Real.exp (-(β * M)) / ∑ j, Real.exp (-(β * E j)) ∧
    AtLeast (Real.exp (-(β * M)) / ∑ j, Real.exp (-(β * E j))) (thermal E β) := by
  have hZ : 0 < ∑ j, Real.exp (-(β * E j)) := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨by positivity, ?_⟩
  rw [AtLeast, thermal, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
  refine Matrix.posSemidef_diagonal_iff.2 fun i => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  rw [← Complex.ofReal_sub]
  refine Complex.zero_le_real.2 (sub_nonneg.2 (div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hZ.le))
  have := mul_le_mul_of_nonneg_left (hM i) hβ
  linarith

end RH.CascadeBoxes

#print axioms RH.CascadeBoxes.third_law
#print axioms RH.CascadeBoxes.never_cold
#print axioms RH.CascadeBoxes.thermal_warm
