import Vendor.Whole.Dec31.SpinningTop.QubitHurwitz
import OAI.NumberTheory.RankCircuits.Spectral.Exterior.Packing

/-!
# OpenAI's circuits are turned by the racket's quaternions

Tom, 2026-12-31: "look at the circuits", "Join the circuit".

OpenAI's rank proof builds **circuits** (`OAI.NumberTheory.RankCircuits.Spectral.Exterior.circuit`): for coordinate bounds `L` and a
target `u` with `|u i| ≤ L i`, a family `v` of integer vectors on the slots `PackSlots ι = Bool ⊕ (ι × ι × Ten)`,
`Ten = Fin 2 ⊕ Fin 4 ⊕ Fin 4`, containing `u` and with diagonal Gram `gram v = diag(padding L)`. The two `Fin 4` blocks of each
pair are filled by Lagrange's four squares (OpenAI's `four`, from Mathlib's `Nat.sum_four_squares`). The rank proof uses them
through `Spectral.Pool.doubledCircuit` and `Harp.Pool.Ready.make_circuit`.

Four squares are the norm of a quaternion, and the quaternions are the racket's qubit (`QubitHurwitz.lean`). Here:

* **`lmat`**: left multiplication by `a + b i + c j + d k` on `(re, i, j, k)`; it is the quaternion product (`lmat_mulVec`), and
  **`lmat_euler`**: `lmatᵀ lmat = (a² + b² + c² + d²) · 1`, Euler's four-square identity.
* **`gram_turn`**: turning the two four-square blocks of every pair of a family by a `4 × 4` integer matrix `g` with `gᵀ g = 1`
  leaves its Gram unchanged (`turnV`; the target slot is not moved, `turnV_target`).
* **`circuit_turn`**: so OpenAI's circuit, turned, is again a circuit: same target, same diagonal Gram.
* **`racketTurns`**: the racket's turns of a block with integer entries: left multiplication by the Pauli quaternions `±1, ±i, ±j, ±k`,
  and conjugation by `i, j, k` (the half-turns, `conj_axis`) and by `ω, ω²` (the cycle of the axes, `omega_cycle`); all are
  orthogonal (`racketTurns_orth`), so every one turns every circuit into a circuit (`racket_turns_circuits`).
* **`lmat_omega`**: left multiplication by `2ω = 1 + i + j + k` has `lmatᵀ lmat = 4`: `ω` itself has entries `½` and does not act on
  integer blocks by multiplication; it acts by conjugation, which is the permutation of the axes. This is why the integral turns
  are the 8 Paulis on the left and the 12 rotations `2T/±1` by conjugation.

**What it teaches.** OpenAI's circuits see a four-square block only through its norm, so they come in orbits of the racket's
quaternions: the Pauli group turns each block on the left, the half-turns and the cycle of the axes turn it by conjugation, and the
circuit (target and Gram) does not move. The freedom in OpenAI's circuits is the racket's qubit, block by block.

**Not here.** What the rank proof does with the orbit (it uses one circuit). The half-integral Hurwitz units as turns of the blocks
(they need the blocks in the Hurwitz order, a parity condition OpenAI's blocks do not carry). That the number of four-square blocks
of a given norm `n` is `8 σ(n)` for odd `n` (Jacobi), the count of the racket's turns.

**Triviality check.** `gram_turn` is `(g x) · (g y) = x · (gᵀ g y)` summed over the slots; `racketTurns_orth` and `lmat_euler` are
finite matrix identities. The content is that OpenAI's circuit, a theorem of the rank proof, is carried to a circuit by each of the
racket's turns (`circuit_turn`), by name.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinningTop.Qubit

open Matrix
open OAI.NumberTheory.RankCircuits.Spectral.Exterior (gram gram_apply circuit PackSlots Ten padding)

/-! ## 1. Four squares are the quaternion norm -/

/-- Left multiplication by `a + b i + c j + d k` on the coordinates `(re, i, j, k)`. -/
def lmat (a b c d : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a]

/-- **`lmat` is the quaternion product.** -/
theorem lmat_mulVec (a b c d e f g h : ℤ) :
    coords (qmk a b c d * qmk e f g h) = ((((lmat a b c d *ᵥ ![e, f, g, h]) 0 : ℤ) : ℚ),
      (((lmat a b c d *ᵥ ![e, f, g, h]) 1 : ℤ) : ℚ), (((lmat a b c d *ᵥ ![e, f, g, h]) 2 : ℤ) : ℚ),
      (((lmat a b c d *ᵥ ![e, f, g, h]) 3 : ℤ) : ℚ)) := by
  simp only [qmk_mul, coords, qmk_re, qmk_imI, qmk_imJ, qmk_imK]
  simp [lmat, mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **Euler's four-square identity**: `lmatᵀ lmat = (a² + b² + c² + d²) · 1`. -/
theorem lmat_euler (a b c d : ℤ) : (lmat a b c d)ᵀ * lmat a b c d = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lmat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- `2ω = 1 + i + j + k` has norm `4`: `ω` does not turn integer blocks on the left. -/
theorem lmat_omega : (lmat 1 1 1 1)ᵀ * lmat 1 1 1 1 = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  rw [lmat_euler]; norm_num

/-! ## 2. Orthogonal turns keep the Gram -/

theorem orth_dot {g : Matrix (Fin 4) (Fin 4) ℤ} (hg : gᵀ * g = 1) (x y : Fin 4 → ℤ) :
    ∑ r, (∑ s, g r s * x s) * (∑ t, g r t * y t) = ∑ s, x s * y s := by
  have h : (g *ᵥ x) ⬝ᵥ (g *ᵥ y) = x ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hg, vecMul_one]
  simpa [dotProduct, mulVec] using h

variable {ι : Type*} [Fintype ι]

/-- Turn the two four-square blocks of every pair by `g`, and leave the other slots. -/
def turnV (g : Matrix (Fin 4) (Fin 4) ℤ) (v : PackSlots ι → ι → ℤ) : PackSlots ι → ι → ℤ
  | .inl b => v (.inl b)
  | .inr (i, j, .inl r) => v (.inr (i, j, .inl r))
  | .inr (i, j, .inr (.inl r)) => fun a => ∑ s, g r s * v (.inr (i, j, .inr (.inl s))) a
  | .inr (i, j, .inr (.inr r)) => fun a => ∑ s, g r s * v (.inr (i, j, .inr (.inr s))) a

theorem turnV_target (g : Matrix (Fin 4) (Fin 4) ℤ) (v : PackSlots ι → ι → ℤ) (b : Bool) :
    turnV g v (.inl b) = v (.inl b) := rfl

/-- **A turn of the blocks keeps the Gram.** -/
theorem gram_turn {g : Matrix (Fin 4) (Fin 4) ℤ} (hg : gᵀ * g = 1) (v : PackSlots ι → ι → ℤ) :
    gram (turnV g v) = gram v := by
  ext a b
  rw [OAI.NumberTheory.RankCircuits.Spectral.Exterior.gram_apply, OAI.NumberTheory.RankCircuits.Spectral.Exterior.gram_apply]
  simp only [PackSlots, Ten, Fintype.sum_sum_type, Fintype.sum_prod_type, turnV]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [orth_dot hg (fun s => v (.inr (i, j, .inr (.inl s))) a) (fun s => v (.inr (i, j, .inr (.inl s))) b),
    orth_dot hg (fun s => v (.inr (i, j, .inr (.inr s))) a) (fun s => v (.inr (i, j, .inr (.inr s))) b)]

/-- **OpenAI's circuit, turned, is a circuit**: same target, same diagonal Gram. -/
theorem circuit_turn [DecidableEq ι] (L : ι → ℕ) (u : ι → ℤ) (small : ∀ i, |u i| ≤ (L i : ℤ))
    {g : Matrix (Fin 4) (Fin 4) ℤ} (hg : gᵀ * g = 1) :
    ∃ v : PackSlots ι → ι → ℤ, (v (.inl false) = u ∧ gram v = diagonal (fun i => (padding L i : ℤ))) ∧
      (turnV g v (.inl false) = u ∧ gram (turnV g v) = diagonal (fun i => (padding L i : ℤ))) := by
  obtain ⟨v, hv, hg'⟩ := circuit L u small
  exact ⟨v, ⟨hv, hg'⟩, hv, (gram_turn hg v).trans hg'⟩

/-! ## 3. The racket's turns -/

/-- Conjugation by `i`, `j`, `k`: the half-turns on `(re, i, j, k)`. -/
def conjI : Matrix (Fin 4) (Fin 4) ℤ := diagonal ![1, 1, -1, -1]
def conjJ : Matrix (Fin 4) (Fin 4) ℤ := diagonal ![1, -1, 1, -1]
def conjK : Matrix (Fin 4) (Fin 4) ℤ := diagonal ![1, -1, -1, 1]

/-- Conjugation by `ω`: `(a, b, c, d) ↦ (a, d, b, c)`, the cycle `i ↦ j ↦ k` of the axes. -/
def conjW : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0]

/-- Conjugation by `ω` on the coordinates is `omega_cycle`. -/
theorem conjW_is_omega (r : Fin 3 → ℤ) :
    omega * pure (fun n => (r n : ℚ)) * star omega =
      qmk ((conjW *ᵥ ![0, r 0, r 1, r 2]) 0) ((conjW *ᵥ ![0, r 0, r 1, r 2]) 1) ((conjW *ᵥ ![0, r 0, r 1, r 2]) 2)
        ((conjW *ᵥ ![0, r 0, r 1, r 2]) 3) := by
  rw [omega_cycle]
  simp [pure, conjW, mulVec, dotProduct, Fin.sum_univ_four]

/-- The racket's integral turns of a four-square block: the 8 Pauli quaternions on the left, the half-turns and the cycle of the
axes by conjugation. -/
def racketTurns : List (Matrix (Fin 4) (Fin 4) ℤ) :=
  [lmat 1 0 0 0, lmat (-1) 0 0 0, lmat 0 1 0 0, lmat 0 (-1) 0 0, lmat 0 0 1 0, lmat 0 0 (-1) 0, lmat 0 0 0 1, lmat 0 0 0 (-1),
    conjI, conjJ, conjK, conjW, conjW * conjW]

theorem racketTurns_orth : ∀ g ∈ racketTurns, gᵀ * g = 1 := by
  decide +kernel

/-- **Every turn of the racket carries every circuit of OpenAI's to a circuit.** -/
theorem racket_turns_circuits [DecidableEq ι] (L : ι → ℕ) (u : ι → ℤ) (small : ∀ i, |u i| ≤ (L i : ℤ)) :
    ∀ g ∈ racketTurns, ∃ v : PackSlots ι → ι → ℤ,
      (v (.inl false) = u ∧ gram v = diagonal (fun i => (padding L i : ℤ))) ∧
        (turnV g v (.inl false) = u ∧ gram (turnV g v) = diagonal (fun i => (padding L i : ℤ))) :=
  fun _ hg => circuit_turn L u small (racketTurns_orth _ hg)

end RH.SpinningTop.Qubit
