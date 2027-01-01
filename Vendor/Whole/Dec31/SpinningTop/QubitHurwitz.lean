import Vendor.Whole.Dec31.SpinningTop.QubitAxes
import Vendor.Whole.Dec29.CircuitPrice.Gates
import Vendor.Whole.Dec31.RootTriangle.NodeUnits

/-!
# The racket's qubit is the node at `2`, and its Hadamard is the circuits' code transform

Tom, 2026-12-31: "look at the circuits", "and check the 2,3,5 work".

`QubitAxes.lean` has the racket's qubit: the body's half-turns, the Pauli matrices and the curve's points of order `2`, one Klein
group over the three axes. Here that qubit is joined to the circuits and to the `2, 3, 5` work.

* **The Pauli matrices are the quaternions.** `rho (a + b i + c j + d k) = a − I (b X + c Y + d Z)` is multiplicative
  (`rho_mul`): `i, j, k ↦ −iX, −iY, −iZ` (`rho_i`, `rho_j`, `rho_k`). So the qubit's `SU(2)` is the unit quaternions, and the
  half-turn of axis `n` is conjugation by the `n`-th quaternion unit (`conj_axis`).
* **The cycle of the axes is a Hurwitz unit.** `ω = (1 + i + j + k)/2` conjugates `(r₁, r₂, r₃)` to `(r₃, r₁, r₂)`
  (`omega_cycle`): `i ↦ j ↦ k ↦ i`, the renaming of the axes `Motion.cycle`. `ω³ = −1` (`omega_cube`).
* **The 24.** The products `± p ωᶜ`, `p ∈ {1, i, j, k}`, `c ∈ {0, 1, 2}`, are 24 distinct quaternions, exactly
  `±1, ±i, ±j, ±k, (±1 ± i ± j ± k)/2` (`hurwitz_from_racket`): the half-turns and the cycle of the axes generate the Hurwitz units,
  the binary tetrahedral group. The tree counts these `24` as the turns of the one supersingular node at `2`
  (`RH.RootTriangle.turns_match`: `24 = 24/(2 − 1)`, through `RH.TwinLink.hurwitz_length`, the Hurwitz units among the 120 unit
  icosians).
* **The Hadamard is the circuits' gate.** The Hadamard of `QubitAxes` is `RH.CircuitPrice.hadamard` (`had_eq_circuit`), and on `n`
  qubits the code transform of OpenAI's `CodeTensor`, whose prices the tree's proof of RH uses, is that gate on every qubit
  (`code_is_racket_hadamard`, from `RH.CircuitPrice.code_eq_layer`). On the curve the same gate is the twist by `−1`
  (`Qubit.flip_equation`). One-qubit gates cost nothing in OpenAI's price (`RH.CircuitPrice.price_layer_le`): relabelling the
  axes is free, and only an entangling gate costs a wire.

**The ladder `(2, 3, n)`.** The half-turns and the cycle of the axes give the group `(2, 3, 3)`: the 24 Hurwitz units, the node at
`2`. Adding the swaps of two axes (the Clifford gates `S`, `H` of `QubitAxes`) gives `(2, 3, 4)`, the binary octahedral group of 48,
one qubit's Clifford group; `H` needs `√2` and on the curve the twist by `−1`, so it is not over `ℚ`. Going to the fifth turn gives
`(2, 3, 5)`, the 120 unit icosians of `RH.TwinLink`, whose lattice over `ℤ[φ]` is `E₈`, the lattice over `ℤ[ζ_p]` at `p = 2, 3, 5`
of `RH.RootTriangle.e8_cyclotomic`. `1/2 + 1/3 + 1/n > 1` exactly for `n = 3, 4, 5`. The ladder is a reading: here only its first
step, `(2, 3, 3)`, is proved.

**What it teaches.** The tennis racket's symmetries, its three half-turns and the renaming of its axes, lifted to the qubit, are
the 24 Hurwitz units: the turns of the one supersingular node at `2`. The racket's qubit is that node. Its Hadamard is the gate
that OpenAI's code transform applies on every qubit, and on the curve it is the twist by `−1`.

**Not here.** That the Hurwitz units here are the same 24 as the tree's icosian list `RH.TwinLink.hurwitz` element by element (they
are written in different coordinates; the count is joined). The octahedral and icosahedral steps. The circuits of
`OAI.NumberTheory.RankCircuits` (`Spectral.Exterior.circuit`, integer vectors with a prescribed diagonal Gram): not joined here.

**Triviality check.** `rho_mul`, `conj_axis`, `omega_cycle` are quaternion identities checked coordinate by coordinate;
`hurwitz_from_racket` is a finite check by the kernel. The content is that the racket's own symmetries generate exactly the 24 and
nothing more, the number the tree gets from the node at `2`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinningTop.Qubit

open Matrix Complex Quaternion

/-! ## 1. The Pauli matrices are the quaternions -/

/-- `a + b i + c j + d k ↦ a − I (b X + c Y + d Z)`. -/
def rho (q : ℍ[ℚ]) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((q.re : ℚ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    I • (((q.imI : ℚ) : ℂ) • pauli 0 + ((q.imJ : ℚ) : ℂ) • pauli 1 + ((q.imK : ℚ) : ℂ) • pauli 2)

/-- **The quaternions multiply as the Pauli matrices.** -/
theorem rho_mul (q r : ℍ[ℚ]) : rho (q * r) = rho q * rho r := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [rho, pauli, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, pow_zero] <;> constructor <;> ring

theorem rho_one : rho 1 = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [rho, pauli]

theorem rho_i : rho ⟨0, 1, 0, 0⟩ = -I • pauli 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [rho, pauli]

theorem rho_j : rho ⟨0, 0, 1, 0⟩ = -I • pauli 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [rho, pauli]

theorem rho_k : rho ⟨0, 0, 0, 1⟩ = -I • pauli 2 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [rho, pauli]

/-! ## 2. The half-turns and the cycle of the axes -/

/-- The quaternion `a + b i + c j + d k`. -/
def qmk (a b c d : ℚ) : ℍ[ℚ] := ⟨a, b, c, d⟩

@[simp] theorem qmk_re (a b c d : ℚ) : (qmk a b c d).re = a := rfl
@[simp] theorem qmk_imI (a b c d : ℚ) : (qmk a b c d).imI = b := rfl
@[simp] theorem qmk_imJ (a b c d : ℚ) : (qmk a b c d).imJ = c := rfl
@[simp] theorem qmk_imK (a b c d : ℚ) : (qmk a b c d).imK = d := rfl

theorem qmk_mul (a b c d e f g h : ℚ) : qmk a b c d * qmk e f g h =
    qmk (a * e - b * f - c * g - d * h) (a * f + b * e + c * h - d * g) (a * g - b * h + c * e + d * f)
      (a * h + b * g - c * f + d * e) := by
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem qmk_star (a b c d : ℚ) : star (qmk a b c d) = qmk a (-b) (-c) (-d) := by ext <;> simp

theorem qmk_neg (a b c d : ℚ) : -qmk a b c d = qmk (-a) (-b) (-c) (-d) := by ext <;> simp

theorem qmk_eq {a b c d e f g h : ℚ} : qmk a b c d = qmk e f g h ↔ a = e ∧ b = f ∧ c = g ∧ d = h := by
  constructor
  · intro h
    exact ⟨congrArg QuaternionAlgebra.re h, congrArg QuaternionAlgebra.imI h, congrArg QuaternionAlgebra.imJ h,
      congrArg QuaternionAlgebra.imK h⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem one_qmk : (1 : ℍ[ℚ]) = qmk 1 0 0 0 := by ext <;> simp

/-- The three quaternion units `i, j, k`. -/
def qax : Fin 3 → ℍ[ℚ] := ![qmk 0 1 0 0, qmk 0 0 1 0, qmk 0 0 0 1]

/-- The pure quaternion of a spin `(r₁, r₂, r₃)`. -/
def pure (r : Fin 3 → ℚ) : ℍ[ℚ] := qmk 0 (r 0) (r 1) (r 2)

/-- **The half-turn of axis `n` is conjugation by the `n`-th unit.** -/
theorem conj_axis (n : Fin 3) (r : Fin 3 → ℚ) :
    qax n * pure r * star (qax n) = pure ((halfTurn n).map (Int.cast : ℤ → ℚ) *ᵥ r) := by
  fin_cases n <;>
    simp [qax, pure, qmk_star, qmk_mul, qmk_eq, halfTurn, mulVec, dotProduct, Fin.sum_univ_three, diagonal_apply] <;>
    (repeat' constructor) <;> ring

/-- `ω = (1 + i + j + k)/2`. -/
def omega : ℍ[ℚ] := qmk (1 / 2) (1 / 2) (1 / 2) (1 / 2)

/-- **The cycle of the axes is conjugation by `ω`**: `i ↦ j ↦ k ↦ i`. -/
theorem omega_cycle (r : Fin 3 → ℚ) : omega * pure r * star omega = pure ![r 2, r 0, r 1] := by
  simp only [omega, pure, qmk_star, qmk_mul, qmk_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

theorem omega_unit : omega * star omega = 1 := by
  simp only [omega, qmk_star, qmk_mul, one_qmk, qmk_eq]; norm_num

theorem omega_cube : omega ^ 3 = -1 := by
  simp only [omega, pow_succ, pow_zero, one_qmk, qmk_mul, qmk_neg, qmk_eq]; norm_num

/-! ## 3. The racket generates the 24 Hurwitz units -/

/-- The coordinates of a quaternion. -/
def coords (q : ℍ[ℚ]) : ℚ × ℚ × ℚ × ℚ := (q.re, q.imI, q.imJ, q.imK)

/-- `± p ωᶜ` with `p ∈ {1, i, j, k}`, `c ∈ {0, 1, 2}`. -/
def racketUnits : List ℍ[ℚ] :=
  [1, -1].flatMap fun s : ℍ[ℚ] => [1, qax 0, qax 1, qax 2].flatMap fun p => [0, 1, 2].map fun c : ℕ => s * p * omega ^ c

/-- `±1, ±i, ±j, ±k, (±1 ± i ± j ± k)/2`. -/
def hurwitzCoords : List (ℚ × ℚ × ℚ × ℚ) :=
  [(1, 0, 0, 0), (-1, 0, 0, 0), (0, 1, 0, 0), (0, -1, 0, 0), (0, 0, 1, 0), (0, 0, -1, 0), (0, 0, 0, 1), (0, 0, 0, -1)] ++
    ([1 / 2, -1 / 2].flatMap fun a => [1 / 2, -1 / 2].flatMap fun b => [1 / 2, -1 / 2].flatMap fun c =>
      [1 / 2, -1 / 2].map fun d => (a, b, c, d))

/-- The products `± p ωᶜ`, in the order of `racketUnits`. -/
def racketCoords : List (ℚ × ℚ × ℚ × ℚ) :=
  [(1, 0, 0, 0), (1 / 2, 1 / 2, 1 / 2, 1 / 2), (-1 / 2, 1 / 2, 1 / 2, 1 / 2), (0, 1, 0, 0), (-1 / 2, 1 / 2, -1 / 2, 1 / 2),
    (-1 / 2, -1 / 2, -1 / 2, 1 / 2), (0, 0, 1, 0), (-1 / 2, 1 / 2, 1 / 2, -1 / 2), (-1 / 2, 1 / 2, -1 / 2, -1 / 2), (0, 0, 0, 1),
    (-1 / 2, -1 / 2, 1 / 2, 1 / 2), (-1 / 2, -1 / 2, 1 / 2, -1 / 2), (-1, 0, 0, 0), (-1 / 2, -1 / 2, -1 / 2, -1 / 2),
    (1 / 2, -1 / 2, -1 / 2, -1 / 2), (0, -1, 0, 0), (1 / 2, -1 / 2, 1 / 2, -1 / 2), (1 / 2, 1 / 2, 1 / 2, -1 / 2), (0, 0, -1, 0),
    (1 / 2, -1 / 2, -1 / 2, 1 / 2), (1 / 2, -1 / 2, 1 / 2, 1 / 2), (0, 0, 0, -1), (1 / 2, 1 / 2, -1 / 2, -1 / 2),
    (1 / 2, 1 / 2, -1 / 2, 1 / 2)]

theorem racketCoords_eq : racketUnits.map coords = racketCoords := by
  simp only [racketUnits, racketCoords, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.append_nil, qax, omega, pow_succ, pow_zero, one_qmk, qmk_neg, qmk_mul, coords, qmk_re, qmk_imI,
    qmk_imJ, qmk_imK, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
  norm_num

/-- **The racket's half-turns and the cycle of its axes make the 24 Hurwitz units**, each once. -/
theorem hurwitz_from_racket :
    (racketUnits.map coords).Perm hurwitzCoords ∧ (racketUnits.map coords).length = 24 ∧ hurwitzCoords.length = 24 / (2 - 1) := by
  rw [racketCoords_eq]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The count is the tree's count of the turns of the node at `2`. -/
theorem hurwitz_count_is_node : hurwitzCoords.length = RH.TwinLink.hurwitz.length :=
  (RH.RootTriangle.turns_match.1).symm ▸ (by decide)

/-! ## 4. The Hadamard is the circuits' gate -/

theorem had_eq_circuit : had = (RH.CircuitPrice.hadamard : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [had, RH.CircuitPrice.hadamard]

/-- **OpenAI's code transform on `n` qubits is the racket's Hadamard on every qubit.** -/
theorem code_is_racket_hadamard (n : ℕ) : RH.OpenAIERH.Tensor.code ℂ n = RH.CircuitPrice.layer (fun _ => had) := by
  rw [had_eq_circuit]; exact RH.CircuitPrice.code_eq_layer

end RH.SpinningTop.Qubit
