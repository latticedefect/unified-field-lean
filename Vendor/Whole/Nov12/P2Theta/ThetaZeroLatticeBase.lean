import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# The lattice `½ + τ/2 + ℤ + ℤτ` lies in the zero set of `jacobiTheta₂ (·) τ`

`jacobiTheta₂_half_add_half_tau`: `θ(½ + τ/2; τ) = 0` for every `τ`, by reindexing the defining
sum under `n ↦ -1 - n`. `jacobiTheta₂_zero_lattice`: `θ(½ + τ/2 + m + nτ; τ) = 0` for all
`m n : ℤ`, from the two functional equations of `jacobiTheta₂` in Mathlib.

These are the zeros that the theta product of `RH.Thesis.ThetaZerosLattice` matches: the ratio of
`jacobiTheta₂` to that product is entire because both vanish on this lattice.
-/

namespace RH.Thesis.ThetaLeeYang

open Complex Real

noncomputable section

/-! ## Step 1: the half-lattice point `½ + τ/2` is a zero, unconditionally -/

/-- The involution `n ↦ -1 - n` on `ℤ` that reindexes the theta sum at `z = ½+τ/2` into its own
negation: `n² + n` is invariant under it, and the extra sign is an odd multiple of `πI`. -/
private def negShiftEquiv : ℤ ≃ ℤ where
  toFun n := -1 - n
  invFun n := -1 - n
  left_inv n := by ring
  right_inv n := by ring

@[simp] private lemma negShiftEquiv_apply (n : ℤ) : negShiftEquiv n = -1 - n := rfl

/-- The algebraic heart: at `z = ½+τ/2`, the summand at `-1-n` is exactly minus the summand at
`n`. Since `2z - τ = 1` for this `z`, the exponent shift `A(-1-n) - A(n)` collapses to the single
odd multiple `-(2n+1)·πI` of `πI`, whose exponential is `-1` by `Complex.exp_pi_mul_I` and
periodicity (`Complex.exp_int_mul_two_pi_mul_I`). -/
private lemma term_neg_shift (n : ℤ) (τ : ℂ) :
    jacobiTheta₂_term (-1 - n) (1 / 2 + τ / 2) τ = - jacobiTheta₂_term n (1 / 2 + τ / 2) τ := by
  have hz : jacobiTheta₂_term (-1 - n) (1 / 2 + τ / 2) τ
      = jacobiTheta₂_term n (1 / 2 + τ / 2) τ
        * Complex.exp (((-n : ℤ) : ℂ) * (2 * π * I) - π * I) := by
    unfold jacobiTheta₂_term
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp : Complex.exp (((-n : ℤ) : ℂ) * (2 * π * I) - π * I) = -1 := by
    rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    norm_num
  rw [hz, hexp, mul_neg_one]

/-- **`θ(½+τ/2;τ) = 0`, unconditionally.** No case split on `τ.im` is needed: the defining sum
(junk-valued `0` when `τ.im ≤ 0`, by `jacobiTheta₂_undef`) equals its own negation via the
reindexing `negShiftEquiv` (`Equiv.tsum_eq`, unconditional) together with `term_neg_shift`
(pure algebra) and `tsum_neg` (unconditional) — this is exactly the pattern already used,
unconditionally, in `jacobiTheta₂_neg_left`/`jacobiTheta₂'_neg_left` in `TwoVariable.lean`. -/
theorem jacobiTheta₂_half_add_half_tau (τ : ℂ) :
    jacobiTheta₂ (1 / 2 + τ / 2) τ = 0 := by
  have hself : jacobiTheta₂ (1 / 2 + τ / 2) τ = - jacobiTheta₂ (1 / 2 + τ / 2) τ := by
    unfold jacobiTheta₂
    rw [← tsum_neg]
    rw [← negShiftEquiv.tsum_eq (fun n : ℤ => jacobiTheta₂_term n (1 / 2 + τ / 2) τ)]
    refine tsum_congr (fun n => ?_)
    rw [negShiftEquiv_apply]
    exact term_neg_shift n τ
  have hSS : jacobiTheta₂ (1 / 2 + τ / 2) τ + jacobiTheta₂ (1 / 2 + τ / 2) τ = 0 := by
    nth_rewrite 1 [hself]; ring
  have h2 : (2 : ℂ) * jacobiTheta₂ (1 / 2 + τ / 2) τ = 0 := by linear_combination hSS
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ## Step 2: the whole lattice `½ + τ/2 + m + nτ` -/

/-- `z ↦ z + m` (`m : ℤ`) preserves `θ(·;τ)`, via `jacobiTheta₂_add_left`'s period-1 identity
and `Function.Periodic.sub_int_mul_eq`. -/
private lemma jacobiTheta₂_add_int_left (τ z : ℂ) (m : ℤ) :
    jacobiTheta₂ (z + (m : ℂ)) τ = jacobiTheta₂ z τ := by
  have hper : Function.Periodic (jacobiTheta₂ · τ) (1 : ℂ) := fun w => jacobiTheta₂_add_left w τ
  have h := hper.sub_int_mul_eq (x := z) (-m)
  rwa [show z - (((-m : ℤ) : ℂ) * 1) = z + (m : ℂ) by push_cast; ring] at h

/-- `z ↦ z + nτ` (`n : ℤ`) preserves vanishing of `θ(·;τ)` (not the full functional equation —
only that zero propagates, which is all Step 2 needs), by iterating
`jacobiTheta₂_add_left'`'s cocycle identity `θ(z+τ;τ) = cexp(-πI(τ+2z))·θ(z;τ)` — the cocycle
factor is a complex exponential, hence never `0`. -/
private lemma jacobiTheta₂_zero_shift_tau (τ z : ℂ) (hz : jacobiTheta₂ z τ = 0) (n : ℤ) :
    jacobiTheta₂ (z + (n : ℂ) * τ) τ = 0 := by
  induction n using Int.induction_on with
  | zero => simpa using hz
  | succ k ih =>
      push_cast at ih
      have hshift := jacobiTheta₂_add_left' (z + (k : ℂ) * τ) τ
      have heq : z + (((k : ℤ) + 1 : ℤ) : ℂ) * τ = (z + (k : ℂ) * τ) + τ := by push_cast; ring
      rw [heq, hshift, ih, mul_zero]
  | pred k ih =>
      have hshift := jacobiTheta₂_add_left' (z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * τ) τ
      have heq1 : (z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * τ) + τ = z + ((-(k : ℤ) : ℤ) : ℂ) * τ := by
        push_cast; ring
      rw [heq1, ih] at hshift
      exact (mul_eq_zero.mp hshift.symm).resolve_left (Complex.exp_ne_zero _)

/-- **Every point of the lattice `½ + τ/2 + m + nτ` (`m n : ℤ`) is a zero of `θ(·;τ)`.**
Step 1 gives the base point; `jacobiTheta₂_zero_shift_tau` walks it by `nτ`;
`jacobiTheta₂_add_int_left` walks it by the integer `m`. -/
theorem jacobiTheta₂_zero_lattice (τ : ℂ) (m n : ℤ) :
    jacobiTheta₂ (1 / 2 + τ / 2 + m + n * τ) τ = 0 := by
  have h0 : jacobiTheta₂ (1 / 2 + τ / 2) τ = 0 := jacobiTheta₂_half_add_half_tau τ
  have h1 : jacobiTheta₂ ((1 / 2 + τ / 2) + (n : ℂ) * τ) τ = 0 :=
    jacobiTheta₂_zero_shift_tau τ (1 / 2 + τ / 2) h0 n
  have h2 : jacobiTheta₂ (((1 / 2 + τ / 2) + (n : ℂ) * τ) + (m : ℂ)) τ = 0 := by
    rw [jacobiTheta₂_add_int_left]; exact h1
  have heq : ((1 / 2 + τ / 2) + (n : ℂ) * τ) + (m : ℂ) = 1 / 2 + τ / 2 + (m : ℂ) + (n : ℂ) * τ := by
    ring
  rwa [heq] at h2

/-! ## Step 3: the triple-product converse -/

/-- **The zeros of `θ(·;τ)` lie on the lattice.** Every zero of `jacobiTheta₂ (·) τ`, `Im τ > 0`, is
`½ + τ/2 + m + nτ` for integers `m, n`. On the proof path: it is `G4` of the P2 theta chain, the input that puts the
theta chain's zeros on `Re z = ½ + ℤ`; `RH.Thesis.ThetaZerosLattice.thetaZerosLattice_holds` proves it from the
triple product. -/
def ThetaZerosLattice : Prop :=
  ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ, jacobiTheta₂ z τ = 0 →
    ∃ m n : ℤ, z = 1 / 2 + τ / 2 + m + n * τ

/-! ## Step 4: for purely imaginary `τ`, zeros have real part in `½ + ℤ` -/

/-- **The Lee-Yang property in the fugacity variable, for purely imaginary `τ`** (conditional on
the triple-product converse `ThetaZerosLattice`): every zero `z` of `θ(·;τ)` has
`z.re ∈ ½ + ℤ`. From `ThetaZerosLattice`, `z = ½+τ/2+m+nτ`; with `τ.re = 0`, both `(τ/2).re` and
`(nτ).re` vanish, leaving `z.re = ½+m`. -/
theorem theta_zeros_re_half (h : ThetaZerosLattice) {τ : ℂ} (hτ : 0 < τ.im) (hre : τ.re = 0)
    {z : ℂ} (hz : jacobiTheta₂ z τ = 0) : ∃ m : ℤ, z.re = 1 / 2 + m := by
  obtain ⟨m, n, hzeq⟩ := h τ hτ z hz
  refine ⟨m, ?_⟩
  rw [hzeq]
  simp [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, hre]

end

end RH.Thesis.ThetaLeeYang
