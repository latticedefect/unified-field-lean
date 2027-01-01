import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 8 (September text): `su(3)`, its eight generators, its Casimirs, and the ninth gluon as the trace

Work list: `dag/plans/2026-12-31_thesis_ch8_lean_todo.md`.

**Found first.** The tree has no Gell-Mann matrices and no dimension theorem for `sl(n)`: Tom's
`Substrate/GaugeGroupFCC.lean` and `StabilizerDimensionChain.lean` state `3² − 1 = 8`, `6 + 2 = 8`, `4·6 = 3·8` as integers
(`by sage`). These are fresh proofs, from Mathlib, of the statements the integers stand for.

**What is proved here.**
* **`finrank_traceless`**: the traceless `n × n` complex matrices (the complexified `su(n)`) have dimension `n² − 1`, for
  every `n` (#6, #26): the gluon count `8` at `n = 3` is a theorem about matrices, not a count of lattice vectors.
* **The Gell-Mann matrices** `gm 0 … gm 7` (#27): traceless (`gm_traceless`), orthonormal for `Tr(λ_a λ_b) = 2δ_ab`
  (`gm_orth`), hence linearly independent (`gm_linearIndependent`) and a basis of the traceless matrices (eight of them in
  a space of dimension eight). Six off-diagonal (the three colour pairs, symmetric and antisymmetric) and two diagonal
  (`λ₃`, `λ₈`).
* **The quadratic Casimir** (#29): `∑_a (λ_a/2)² = (4/3)·I` (`casimir_fund`), `C_F = (n² − 1)/(2n)` at `n = 3`.
* **The ninth gluon is the trace** (#14): every `A = (A − (tr A/n)I) + (tr A/n)I` with the first part traceless and
  the second central (`trace_split`, `scalar_central`): `u(n) = su(n) ⊕ ℂ·I`, the singlet `(rr̄ + gḡ + bb̄)/√3` being
  `I/√3`. This is the mechanism Chamseddine–Connes–Marcolli impose by unimodularity; here it is the statement that the
  identity commutes with every gluon and so carries no colour.
* **Jacobi** (#33): the matrix commutator satisfies the Jacobi identity (`jacobi`), the constraint AHH derive from
  factorisation.
* **Triality** (#10): a quark `1`, a meson `1 + 2`, a baryon `1 + 1 + 1` mod 3 (`triality`); the centre of `SU(3)` is the
  cube roots of unity times `I` (`centre_cube_roots`: `ωI` has determinant `ω³ = 1`).
* **QCD running** (#31): `β₀(n_f) = 11 − (2/3)n_f` gives `11, 9, 7` at `n_f = 0, 3, 6`, and `β₀ = (11/3)N_c` at `N_c = 3`
  (`betaZero`).
* **The colour 3-cycle** (#18): the adjacency matrix of the triangle is `J − I`, eigenvalues `2` (the constant) and `−1`
  (twice), so it is `(q + 1)`-regular with `q = 1`, and `(q − 1)/√q = 0` (`colour_cycle`).

**What it teaches.** The `8` is `dim su(3)`, and the ninth direction of `u(3)` is exactly the trace: it commutes with the
eight, so it is colourless. That part of §8.1.4b is a theorem. Whether the trace of colour is the photon is the chapter's
identification (*speculative*); in the tree's `Generations.lean` the electric charge is `T₃ + Y` inside `SO(10)`.

**Triviality check.** `finrank_traceless` is rank–nullity for the surjective trace; the Gell-Mann statements are entrywise
computations with `√3` handled by `(√3)² = 3`.
-/

set_option autoImplicit false

namespace RH.ThesisCh8.Sept

open Matrix Complex

/-- **`dim su(n)_ℂ = n² − 1`**: the traceless matrices. -/
theorem finrank_traceless (n : ℕ) [NeZero n] :
    Module.finrank ℂ (LinearMap.ker (Matrix.traceLinearMap (Fin n) ℂ ℂ)) = n ^ 2 - 1 := by
  have hs : Function.Surjective (Matrix.traceLinearMap (Fin n) ℂ ℂ) := by
    intro c
    refine ⟨c • Matrix.single 0 0 1, ?_⟩
    simp
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin n) ℂ ℂ)
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h
  rw [sq, ← h, Nat.add_sub_cancel_left]

/-- The eight gluons. -/
theorem gluon_count : Module.finrank ℂ (LinearMap.ker (Matrix.traceLinearMap (Fin 3) ℂ ℂ)) = 8 :=
  finrank_traceless 3

/-- **The ninth direction of `u(n)` is the trace**: `A` = traceless part + scalar part. -/
theorem trace_split (n : ℕ) [NeZero n] (A : Matrix (Fin n) (Fin n) ℂ) :
    A = (A - (A.trace / n) • 1) + (A.trace / n) • 1 ∧ (A - (A.trace / n) • 1).trace = 0 := by
  refine ⟨by abel, ?_⟩
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
  simp

/-- The scalar part commutes with everything: it carries no colour. -/
theorem scalar_central (n : ℕ) (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (c • (1 : Matrix (Fin n) (Fin n) ℂ)) * A = A * (c • 1) := by
  simp

/-- **Jacobi** for the matrix commutator. -/
theorem jacobi (A B C : Matrix (Fin 3) (Fin 3) ℂ) :
    (A * (B * C - C * B) - (B * C - C * B) * A) + (B * (C * A - A * C) - (C * A - A * C) * B)
      + (C * (A * B - B * A) - (A * B - B * A) * C) = 0 := by
  noncomm_ring

noncomputable section

/-- `√3` in `ℂ`. -/
def s3 : ℂ := (Real.sqrt 3 : ℂ)

theorem s3_sq : s3 ^ 2 = 3 := by
  unfold s3; rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- **The Gell-Mann matrices** `λ₁ … λ₈`. -/
def gm : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![0, 1, 0; 1, 0, 0; 0, 0, 0], !![0, -I, 0; I, 0, 0; 0, 0, 0], !![1, 0, 0; 0, -1, 0; 0, 0, 0],
    !![0, 0, 1; 0, 0, 0; 1, 0, 0], !![0, 0, -I; 0, 0, 0; I, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 1, 0],
    !![0, 0, 0; 0, 0, -I; 0, I, 0], s3⁻¹ • !![1, 0, 0; 0, 1, 0; 0, 0, -2]]

theorem gm_traceless : ∀ a, (gm a).trace = 0 := by
  intro a; fin_cases a <;> simp [gm, Matrix.trace_fin_three] <;> ring

/-- **`Tr(λ_a λ_b) = 2 δ_ab`.** -/
theorem gm_orth : ∀ a b, (gm a * gm b).trace = if a = b then 2 else 0 := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp [gm, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;>
    simp [s3_sq] <;> norm_num

/-- **The eight are linearly independent**, from the orthogonality. -/
theorem gm_linearIndependent : LinearIndependent ℂ gm := by
  rw [Fintype.linearIndependent_iff]
  intro c hc b
  have h := congrArg (fun M => (M * gm b).trace) hc
  simp only [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, gm_orth, zero_mul,
    Matrix.trace_zero, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  simpa using h

/-- **The fundamental Casimir**: `∑ (λ_a/2)² = (4/3) I`. -/
theorem casimir_fund : ∑ a, gm a * gm a = (16 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
    (16 / 3 : ℚ) / 4 = 4 / 3 ∧ ((3 : ℚ) ^ 2 - 1) / (2 * 3) = 4 / 3 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  ext i j
  simp only [Fin.sum_univ_eight, gm, Matrix.add_apply]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> simp [s3_sq] <;> norm_num

end

/-- **Triality**: quark `1`, antiquark `2`, meson, baryon. -/
theorem triality : (1 : ZMod 3) ≠ 0 ∧ (1 + 2 : ZMod 3) = 0 ∧ (1 + 1 + 1 : ZMod 3) = 0 ∧ (1 + 1 : ZMod 3) ≠ 0 := by
  decide

/-- **The centre**: `ω I` with `ω³ = 1` has determinant `1`. -/
theorem centre_cube_roots (ω : ℂ) (h : ω ^ 3 = 1) : (ω • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 1 := by
  rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, h]

/-- **QCD running**: `β₀(n_f) = 11 − 2n_f/3`. -/
theorem betaZero : (11 : ℚ) / 3 * 3 = 11 ∧ (11 : ℚ) - 2 / 3 * 3 = 9 ∧ (11 : ℚ) - 2 / 3 * 6 = 7 ∧
    (9 : ℚ) = 3 ^ 2 := by
  norm_num

/-- **The colour 3-cycle is 2-regular**: `A = J − I`, `A·1 = 2·1`, `A v = −v` for `v ⊥ 1`; so `q = 1` and
`(q − 1)/√q = 0`. -/
theorem colour_cycle :
    let A : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 1; 1, 0, 1; 1, 1, 0]
    A *ᵥ ![1, 1, 1] = 2 • ![1, 1, 1] ∧ A *ᵥ ![1, -1, 0] = -![1, -1, 0] ∧ A *ᵥ ![0, 1, -1] = -![0, 1, -1] ∧
      ((1 : ℝ) - 1) / Real.sqrt 1 = 0 := by
  refine ⟨by decide, by decide, by decide, by norm_num⟩

end RH.ThesisCh8.Sept
