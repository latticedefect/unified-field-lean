import Vendor.Whole.Jan01.LightVortex.FlipTurn

/-!
# Two passes on a spinor: its two phases can only be kept or exchanged

Tom, 2027-01-01: "now find why two passes bring the phase back".

`Twelve.lean` put in the rule that two passes through the twelve contacts bring a phase back, and `FlipTurn.lean` that a pass is a turn and not a mirror, and that the electron is the pair of a phase and its twelvefold. The reason for the two is the mirror in time, which the tree had; it is in `NodePass.lean`. Here is what it does to a spinor, and that all three follow from one relation.

**What is put in.** A pass is a motion: something `A` that can be undone. It makes one step `D` into twelve, one for each contact: `A D = D¹² A` (`IsPass`).

**1. Two components, two passes.**
* **`kept_or_exchanged`**: let `D` turn two components by the phases `x` and `y`. A motion can move phases about and cannot make new ones, so a pass keeps both or exchanges them. **`two_passes_back`**: so after two passes each is back, and 143 of it close. With one component only a phase with `x¹¹ = 1` could pass.
* **`passes_are_components`**: with `n` components a pass moves the phases by a permutation, and they are back after as many passes as its order. So the 2 in `143 = 12² − 1` is the number of components of a spinor.

**2. The electron.** **`electron_pair`**: if one of the two phases is that of the electron's round, the other is its twelvefold, the two are exchanged, and the pass has no diagonal. **`always_minus_one`**: every pass that exchanges is, up to a number, a turn with determinant one, and however that number is chosen the square is `−1`. **`number_moves_nothing`**: a number of size one moves nothing in space. So a matrix of determinant `−1` moves space as a turn does.

**3. Light makes the same relation, by a stretch.** **`stretch_is_pass`**: the boost by `log 12` makes one light-like step into twelve, and never comes back. So the relation has two kinds of solution: a stretch, which grows for ever, and a flip, which is back after four.

**What it teaches.** A phase of a spinor has nowhere to go but to the other component and back. Light meets the twelve by growing, and the electron, which is held, by turning over.

**What does not come out.** That a pass makes one step into twelve, and that what it acts on is held, two numbers and not a field: these are put in. So is the smallest cell, as before. That the thing is a spinor is put in with its two components; what comes out is the 143 and the sign. With three components that go round, the count would be `12³ − 1 = 1727`, and the three colours do not do that: their phase is a third of a turn. A quark's spin is still not touched.

**Triviality check.** `two_passes_back` is that a permutation of two things has the square one. The content is that the relation leaves nothing else, and that the same relation is the stretch's.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Matrix

/-- **A pass**: a motion `A` that makes one step `D` into twelve. -/
def IsPass {n : ℕ} (A D : Matrix (Fin n) (Fin n) ℂ) : Prop := A * D = D ^ 12 * A

/-! ## 1. Two components, two passes -/

/-- What a pass does to each pair of components. -/
theorem pass_entry {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℂ} (h : IsPass A (diagonal d)) {i j : Fin n} (hA : A i j ≠ 0) : d i ^ 12 = d j := by
  have e := congrFun (congrFun h i) j
  rw [diagonal_pow, mul_diagonal, diagonal_mul] at e
  refine mul_right_cancel₀ hA ?_
  rw [mul_comm (d j)]; exact e.symm

/-- **With `n` components a pass moves the phases by a permutation**, and each is back after as many passes as its order. -/
theorem passes_are_components {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℂ} (h : IsPass A (diagonal d)) (hA : A.det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i, d (σ i) ^ 12 = d i) ∧ ∀ i, d i ^ 12 ^ orderOf σ = d i := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), ∏ i, A (σ i) i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hA (by rw [det_apply]; exact Finset.sum_eq_zero fun σ _ => by rw [hn σ, smul_zero])
  have s : ∀ i, d (σ i) ^ 12 = d i := fun i => pass_entry h (Finset.prod_ne_zero_iff.1 hσ i (Finset.mem_univ i))
  have m : ∀ (k : ℕ) i, d ((σ ^ k) i) ^ 12 ^ k = d i := fun k => by
    induction k with
    | zero => intro i; simp
    | succ k ih => intro i; rw [pow_succ' σ, Equiv.Perm.mul_apply, pow_succ' 12, pow_mul, s, ih]
  exact ⟨σ, s, fun i => by have := m (orderOf σ) i; rwa [pow_orderOf_eq_one, Equiv.Perm.one_apply] at this⟩

/-- **Two components are kept or exchanged.** -/
theorem kept_or_exchanged {A : Matrix (Fin 2) (Fin 2) ℂ} {x y : ℂ} (h : IsPass A (diagonal ![x, y])) (hA : A.det ≠ 0) : (x ^ 12 = x ∧ y ^ 12 = y) ∨ (x ^ 12 = y ∧ y ^ 12 = x) := by
  have e00 : A 0 0 ≠ 0 → x ^ 12 = x := fun k => by have := pass_entry h k; simpa only [cons_val_zero] using this
  have e01 : A 0 1 ≠ 0 → x ^ 12 = y := fun k => by have := pass_entry h k; simpa only [cons_val_zero, cons_val_one] using this
  have e10 : A 1 0 ≠ 0 → y ^ 12 = x := fun k => by have := pass_entry h k; simpa only [cons_val_zero, cons_val_one] using this
  have e11 : A 1 1 ≠ 0 → y ^ 12 = y := fun k => by have := pass_entry h k; simpa only [cons_val_zero, cons_val_one] using this
  by_cases a : A 0 0 * A 1 1 = 0
  · have b : A 0 1 * A 1 0 ≠ 0 := fun b => hA (by rw [det_fin_two, a, b, sub_zero])
    exact Or.inr ⟨e01 (left_ne_zero_of_mul b), e10 (right_ne_zero_of_mul b)⟩
  · exact Or.inl ⟨e00 (left_ne_zero_of_mul a), e11 (right_ne_zero_of_mul a)⟩

/-- **Two passes bring the phases of a spinor back**, and 143 of each close. -/
theorem two_passes_back {A : Matrix (Fin 2) (Fin 2) ℂ} {x y : ℂ} (h : IsPass A (diagonal ![x, y])) (hA : A.det ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) : ((x ^ 12) ^ 12 = x ∧ (y ^ 12) ^ 12 = y) ∧ x ^ 143 = 1 ∧ y ^ 143 = 1 := by
  have t : (x ^ 12) ^ 12 = x ∧ (y ^ 12) ^ 12 = y := by
    rcases kept_or_exchanged h hA with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨by rw [a, a], by rw [b, b]⟩
    · exact ⟨by rw [a, b], by rw [b, a]⟩
  have c : ∀ {z : ℂ}, z ≠ 0 → (z ^ 12) ^ 12 = z → z ^ 143 = 1 := fun {z} hz k => by
    have := (twice_twelve_iff hz).1
    rw [RH.TwelveRound.ringing_seven.1] at this
    exact this.1 k
  exact ⟨t, c hx t.1, c hy t.2⟩

/-! ## 2. The electron -/

/-- **The electron's partner is its twelvefold, and a pass exchanges them.** -/
theorem electron_pair {A : Matrix (Fin 2) (Fin 2) ℂ} {y : ℂ} (h : IsPass A (diagonal ![roundTurn 428, y])) (hA : A.det ≠ 0) : y = roundTurn 428 ^ 12 ∧ roundTurn 428 ≠ y ∧ MakesPass A (roundTurn 428) ∧ A 0 0 = 0 ∧ A 1 1 = 0 := by
  have z0 : roundTurn 428 ≠ 0 := Complex.exp_ne_zero _
  have h11 : roundTurn 428 ^ 12 ≠ roundTurn 428 := fun e => by have := (roundTurn_pow _ _).1 ((same_hand_iff z0).1 e); omega
  have k := kept_or_exchanged h hA
  rcases k with ⟨a, -⟩ | ⟨a, b⟩
  · exact absurd a h11
  · have ne : roundTurn 428 ≠ y := fun e => h11 (by rw [a]; exact e.symm)
    have sh : A * diagonal ![roundTurn 428, y] = diagonal ![y, roundTurn 428] * A := by
      rw [show A * diagonal ![roundTurn 428, y] = diagonal ![roundTurn 428, y] ^ 12 * A from h, diagonal_pow]
      congr 2; funext i; fin_cases i
      · exact a
      · exact b
    refine ⟨a.symm, ne, ?_, exchange_shape ne sh⟩
    rw [MakesPass, both, a]; exact h

/-- **An exchange is a turn up to a number, and its square is `−1` however the number is chosen.** -/
theorem always_minus_one {A : Matrix (Fin 2) (Fin 2) ℂ} {x y : ℂ} (hxy : x ≠ y) (h : A * diagonal ![x, y] = diagonal ![y, x] * A) (hA : A.det ≠ 0) :
    (∃ c : ℂ, (c • A).det = 1) ∧ ∀ c : ℂ, (c • A).det = 1 → (c • A) * (c • A) = -1 := by
  have dc : ∀ c : ℂ, (c • A).det = c ^ 2 * A.det := fun c => by rw [det_smul, Fintype.card_fin]
  constructor
  · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (A.det)⁻¹ (n := 2) (by norm_num)
    exact ⟨c, by rw [dc, hc, inv_mul_cancel₀ hA]⟩
  · intro c hc
    have s : (c • A) * diagonal ![x, y] = diagonal ![y, x] * (c • A) := by rw [Matrix.smul_mul, h, Matrix.mul_smul]
    rw [exchange_squares hxy s, hc, neg_smul, one_smul]

/-- **A number of size one moves nothing in space.** So a matrix of determinant `−1` moves space as the turn `iA` does, of determinant one. -/
theorem number_moves_nothing {A : Matrix (Fin 2) (Fin 2) ℂ} : (∀ c : ℂ, ‖c‖ = 1 → ∀ X, RH.PenroseSky.move (c • A) X = RH.PenroseSky.move A X) ∧ (A.det = -1 → (Complex.I • A).det = 1) := by
  refine ⟨fun c hc X => ?_, fun h => ?_⟩
  · have n : c * (starRingEnd ℂ) c = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
    have n' : star c * c = 1 := by rw [mul_comm]; exact n
    rw [RH.PenroseSky.move, RH.PenroseSky.move, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm, n', one_smul]
  · rw [det_smul, Fintype.card_fin, Complex.I_sq, h]; norm_num

/-! ## 3. Light makes the same relation, by a stretch -/

/-- A light-like step. -/
def lightStep : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]

theorem lightStep_pow (n : ℕ) : lightStep ^ n = !![1, (n : ℂ); 0, 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih => rw [pow_succ, ih, lightStep]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- **Light passes the twelve by a stretch**: the boost by `log 12` makes one light-like step into twelve, and no number of such passes comes back. -/
theorem stretch_is_pass : IsPass (RH.PenroseSky.boost (Real.log 12 : ℝ)) lightStep ∧ ∀ n : ℕ, 0 < n → RH.PenroseSky.boost (Real.log 12 : ℝ) ^ n ≠ 1 := by
  have sq12 : Complex.exp ((Real.log 12 : ℝ) / 2) * Complex.exp ((Real.log 12 : ℝ) / 2) = 12 := by
    rw [← Complex.exp_add, add_halves, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num
  have u : Complex.exp ((Real.log 12 : ℝ) / 2) * Complex.exp (-((Real.log 12 : ℝ) / 2)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  constructor
  · rw [IsPass, lightStep_pow, lightStep, RH.PenroseSky.boost]
    generalize Complex.exp ((Real.log 12 : ℝ) / 2) = e at sq12 u
    generalize Complex.exp (-((Real.log 12 : ℝ) / 2)) = f at u
    have k : e = 12 * f := by linear_combination (-e) * u + f * sq12
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact k
  · intro n hn h
    have p : ∀ m : ℕ, (RH.PenroseSky.boost (Real.log 12 : ℝ) ^ m) 0 0 = Complex.exp ((Real.log 12 : ℝ) / 2) ^ m := fun m => by
      have dg : RH.PenroseSky.boost (Real.log 12 : ℝ) = diagonal ![Complex.exp ((Real.log 12 : ℝ) / 2), Complex.exp (-((Real.log 12 : ℝ) / 2))] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [RH.PenroseSky.boost]
      rw [dg, diagonal_pow, diagonal_apply_eq]; simp
    have q := p n
    rw [h, one_apply_eq] at q
    have r : ((12 : ℂ)) ^ n = 1 := by rw [← sq12, mul_pow, ← q, one_mul]
    have r' : (12 : ℕ) ^ n = 1 := by exact_mod_cast r
    exact absurd r' (Nat.one_lt_pow hn.ne' (by norm_num)).ne'

end RH.LightVortex

end

#print axioms RH.LightVortex.pass_entry
#print axioms RH.LightVortex.passes_are_components
#print axioms RH.LightVortex.kept_or_exchanged
#print axioms RH.LightVortex.two_passes_back
#print axioms RH.LightVortex.electron_pair
#print axioms RH.LightVortex.always_minus_one
#print axioms RH.LightVortex.number_moves_nothing
#print axioms RH.LightVortex.lightStep_pow
#print axioms RH.LightVortex.stretch_is_pass
