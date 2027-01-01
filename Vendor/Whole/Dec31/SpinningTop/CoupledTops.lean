import Vendor.Whole.Dec31.SpinningTop.QubitPrice
import Vendor.Whole.Dec14.HeckeLeeYang.HeckeLeeYang

/-!
# Two tops coupled spin to spin: the controlled half-turn

Tom, 2026-12-31: "do the coupling of two tops".

`QubitPrice.lean` took the two-qubit gate from the circuits. Here it is derived from the mechanics of two tops.

**The coupling.** Two spherical tops (their free motion is trivial) with spins `(x, y, z)` and `(x', y', z')`, coupled by the energy
`λ z z'`, the spin–spin coupling along the third axis. In the body frame, as in Euler's equations `dL/dt = L × ∇H` of `Motion`:
`ẋ = λ z' y`, `ẏ = −λ z' x`, `ż = 0`, and the same for the second top with `z` in place of `z'` (`Coupled`).

* **`coupled_rot`**, **`coupled_unique`**: each top turns about its third axis at the rate `λ` times the other's third spin, and
  that is the only motion: `(x, y)(t)` is `(x, y)(0)` turned by the angle `λ z'(0) t` (`rotX`, `rotY`), the third spins are constant.
* **`coupled_controlled_halfTurn`**: **the controlled half-turn.** Start the second top in the same state twice, with the first
  top's third spin `s` once and `−s` once. At the time `t` with `λ s t = π/2` the second top of the one motion is the second top of
  the other after the half-turn about the third axis: `(x', y', z') ↦ (−x', −y', z')`, `halfTurn 2`. The first top decides whether
  the second is turned.

**The quantum gate.** The same coupling on two racket qubits is `Z ⊗ Z`; at a quarter turn `exp(−i π/4 Z ⊗ Z) = (1 − i Z ⊗ Z)/√2`.
* **`ising_quarter`**: `(S† ⊗ S†)(1 − i Z ⊗ Z) = (1 − i) CZ`: up to the racket's phase gates, the quarter-turn coupling is the
  controlled `Z`.
* **`cz_to_cnot`**: `(1 ⊗ H) CZ (1 ⊗ H) = 2 (|0⟩⟨0| ⊗ 1 + |1⟩⟨1| ⊗ X)`: with the racket's Hadamard it is the controlled half-turn,
  the circuits' `cnot` (`cnot_is_controlled_halfTurn`).
* **`ising_schmidt`**, **`ising_cost`**: `1 − i Z ⊗ Z = 1 ⊗ 1 + (−i Z) ⊗ Z` has two terms, so as a gate of the circuits it costs
  exactly one wire, `W {σ j, σ k} · log 2`, the price of the Bell pair it makes (`two_rackets_bell`).

**What it teaches.** The controlled half-turn is not put in by hand: coupling two tops spin to spin along one axis makes each turn
about that axis at a rate set by the other, and after a quarter of the coupling's period the second top has turned by a half-turn
exactly when the first top's spin is reversed. Quantum mechanically it is the Ising coupling `Z ⊗ Z` at a quarter turn, the
controlled `Z` up to free gates, and it costs the one wire that entangling two rackets needs.

**The Lee–Yang model of the coupling.** The Boltzmann operator of the same coupling is `e^{βJ Z ⊗ Z}`, diagonal with the weights
`e^{βJ σσ'}` (`zz_diag`).
* **`ising_two_spins`**: the tree's Lee–Yang partition function of two spins, `RH.Ruelle.NSpinFull.isingZ` with coupling `J`, is
  `e^{−βJ}` times the trace of `e^{βJ Z ⊗ Z}` with fugacity `z_k` on each raised spin.
* **`coupled_leeYang`**: for `J ≥ 0`, `β > 0`, its zeros in one fugacity lie on `|z| = 1` (`RH.HeckeLeeYang.leeYang_circle`).
* **`boltzmann_imaginary`**: at imaginary `β`, `βJ = −iπ/4`, the same weights are those of the quarter-turn gate,
  `e^{−iπ/4 σσ'} = (1 − i σσ')/√2`: the gate `ising_quarter` uses.
So the Lee–Yang zeros of the two-spin Ising model and the controlled half-turn of two tops are one operator, `e^{βJ Z ⊗ Z}`, at
real and at imaginary `β`.

**Not here.** Tops that are not spherical: with unequal moments the free Euler motion (the racket's flip, `half_period`) runs at the
same time as the coupling. The quantisation of the classical coupling (the quantum gate is stated on its own).

**Triviality check.** `coupled_rot` is differentiation of a rotation; the content is `coupled_unique` (every motion is the rotation,
by the conserved `(x − X)² + (y − Y)²`) and the branching of `coupled_controlled_halfTurn`. `ising_quarter`, `cz_to_cnot`,
`ising_schmidt` are `4 × 4` identities; `ising_cost` reads the circuits' `cost`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinningTop.Qubit

open Real

/-! ## 1. The coupled tops -/

/-- Two spherical tops coupled by the energy `λ z z'`. -/
structure Coupled (l : ℝ) (x y z x' y' z' : ℝ → ℝ) : Prop where
  ax : ∀ t, HasDerivAt x (l * z' t * y t) t
  ay : ∀ t, HasDerivAt y (-(l * z' t * x t)) t
  az : ∀ t, HasDerivAt z 0 t
  bx : ∀ t, HasDerivAt x' (l * z t * y' t) t
  byy : ∀ t, HasDerivAt y' (-(l * z t * x' t)) t
  bz : ∀ t, HasDerivAt z' 0 t

/-- `(x₀, y₀)` turned by the angle `w t`. -/
def rotX (x₀ y₀ w t : ℝ) : ℝ := x₀ * Real.cos (w * t) + y₀ * Real.sin (w * t)
def rotY (x₀ y₀ w t : ℝ) : ℝ := -(x₀ * Real.sin (w * t)) + y₀ * Real.cos (w * t)

theorem rotX_deriv (x₀ y₀ w t : ℝ) : HasDerivAt (rotX x₀ y₀ w) (w * rotY x₀ y₀ w t) t := by
  have hc : HasDerivAt (fun t => Real.cos (w * t)) (-Real.sin (w * t) * w) t := by
    simpa using ((hasDerivAt_id t).const_mul w).cos
  have hs : HasDerivAt (fun t => Real.sin (w * t)) (Real.cos (w * t) * w) t := by
    simpa using ((hasDerivAt_id t).const_mul w).sin
  exact ((hc.const_mul x₀).add (hs.const_mul y₀)).congr_deriv (by unfold rotY; ring)

theorem rotY_deriv (x₀ y₀ w t : ℝ) : HasDerivAt (rotY x₀ y₀ w) (-(w * rotX x₀ y₀ w t)) t := by
  have hc : HasDerivAt (fun t => Real.cos (w * t)) (-Real.sin (w * t) * w) t := by
    simpa using ((hasDerivAt_id t).const_mul w).cos
  have hs : HasDerivAt (fun t => Real.sin (w * t)) (Real.cos (w * t) * w) t := by
    simpa using ((hasDerivAt_id t).const_mul w).sin
  exact ((hs.const_mul x₀).neg.add (hc.const_mul y₀)).congr_deriv (by unfold rotX; ring)

/-- **Each top turns about its third axis at the rate set by the other.** -/
theorem coupled_rot (l x₀ y₀ z₀ x₀' y₀' z₀' : ℝ) :
    Coupled l (rotX x₀ y₀ (l * z₀')) (rotY x₀ y₀ (l * z₀')) (fun _ => z₀) (rotX x₀' y₀' (l * z₀)) (rotY x₀' y₀' (l * z₀))
      (fun _ => z₀') :=
  ⟨fun t => rotX_deriv _ _ _ t, fun t => (rotY_deriv _ _ _ t).congr_deriv (by ring), fun t => hasDerivAt_const t _,
    fun t => rotX_deriv _ _ _ t, fun t => (rotY_deriv _ _ _ t).congr_deriv (by ring), fun t => hasDerivAt_const t _⟩

theorem const_of_deriv_zero {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0

/-- A turning pair is the rotation of its start. -/
theorem rot_unique (w : ℝ) {x y : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (w * y t) t) (hy : ∀ t, HasDerivAt y (-(w * x t)) t)
    (t : ℝ) : x t = rotX (x 0) (y 0) w t ∧ y t = rotY (x 0) (y 0) w t := by
  set X := rotX (x 0) (y 0) w
  set Y := rotY (x 0) (y 0) w
  have hf : ∀ s, HasDerivAt (fun s => (x s - X s) ^ 2 + (y s - Y s) ^ 2) 0 s := by
    intro s
    have h1 := ((hx s).sub (rotX_deriv (x 0) (y 0) w s)).pow 2
    have h2 := ((hy s).sub (rotY_deriv (x 0) (y 0) w s)).pow 2
    exact (h1.add h2).congr_deriv (by norm_num <;> ring)
  have h0 := const_of_deriv_zero hf t
  have e0 : X 0 = x 0 ∧ Y 0 = y 0 :=
    ⟨by show rotX _ _ _ 0 = _; simp [rotX], by show rotY _ _ _ 0 = _; simp [rotY]⟩
  simp only [e0.1, e0.2, sub_self] at h0
  have a : (x t - X t) ^ 2 + (y t - Y t) ^ 2 = 0 := by simpa using h0
  have ha := sq_nonneg (x t - X t)
  have hb := sq_nonneg (y t - Y t)
  constructor <;> nlinarith

/-- **That is the only motion.** -/
theorem coupled_unique {l : ℝ} {x y z x' y' z' : ℝ → ℝ} (h : Coupled l x y z x' y' z') (t : ℝ) :
    (x t = rotX (x 0) (y 0) (l * z' 0) t ∧ y t = rotY (x 0) (y 0) (l * z' 0) t ∧ z t = z 0) ∧
      (x' t = rotX (x' 0) (y' 0) (l * z 0) t ∧ y' t = rotY (x' 0) (y' 0) (l * z 0) t ∧ z' t = z' 0) := by
  have hz := const_of_deriv_zero h.az
  have hz' := const_of_deriv_zero h.bz
  have A := rot_unique (l * z' 0) (fun s => (h.ax s).congr_deriv (by rw [hz' s]))
    (fun s => (h.ay s).congr_deriv (by rw [hz' s])) t
  have B := rot_unique (l * z 0) (fun s => (h.bx s).congr_deriv (by rw [hz s]))
    (fun s => (h.byy s).congr_deriv (by rw [hz s])) t
  exact ⟨⟨A.1, A.2, hz t⟩, B.1, B.2, hz' t⟩

/-- **The controlled half-turn.** Two motions whose second tops start alike and whose first tops have third spins `s` and `−s`:
at `λ s t = π/2` the second top of the one is the second top of the other turned by a half-turn about the third axis. -/
theorem coupled_controlled_halfTurn {l s t : ℝ} (hlt : l * s * t = π / 2)
    {x y z x' y' z' X Y Z X' Y' Z' : ℝ → ℝ} (h₁ : Coupled l x y z x' y' z') (h₂ : Coupled l X Y Z X' Y' Z')
    (hz : z 0 = s) (hZ : Z 0 = -s) (hx : X' 0 = x' 0) (hy : Y' 0 = y' 0) (hzz : Z' 0 = z' 0) :
    X' t = -x' t ∧ Y' t = -y' t ∧ Z' t = z' t := by
  obtain ⟨-, b₁x, b₁y, b₁z⟩ := coupled_unique h₁ t
  obtain ⟨-, b₂x, b₂y, b₂z⟩ := coupled_unique h₂ t
  have e1 : l * s * t = π / 2 := hlt
  have e2 : l * -s * t = -(π / 2) := by rw [show l * -s * t = -(l * s * t) by ring, hlt]
  rw [b₁x, b₂x, b₁y, b₂y, b₁z, b₂z, hz, hZ, hx, hy, hzz]
  simp only [rotX, rotY, e1, e2, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  refine ⟨?_, ?_, ?_⟩ <;> (try trivial) <;> ring

/-! ## 2. The quantum gate: the Ising coupling at a quarter turn -/

open Matrix Complex
open scoped Kronecker

/-- `Z ⊗ Z`. -/
def zz : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauli 2 ⊗ₖ pauli 2

/-- The controlled `Z`. -/
def cz : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := diagonal fun p => if p.1 = 1 ∧ p.2 = 1 then -1 else 1

/-- **The quarter-turn coupling is the controlled `Z` up to the racket's phase gates.** -/
theorem ising_quarter : (sGate' ⊗ₖ sGate') * (1 - I • zz) = (1 - I) • cz := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [zz, cz, sGate', pauli, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, kroneckerMap_apply,
      Matrix.one_apply, diagonal_apply, Prod.ext_iff] <;> (try ring_nf) <;> (try simp [I_sq]) <;> (try ring)

/-- **With the racket's Hadamard the controlled `Z` is the controlled half-turn.** -/
theorem cz_to_cnot :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ had) * cz * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ had) =
      (2 : ℂ) • ((RH.CircuitPrice.proj0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) + (RH.CircuitPrice.proj1 ⊗ₖ pauli 0)) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [cz, had, pauli, RH.CircuitPrice.proj0, RH.CircuitPrice.proj1, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, kroneckerMap_apply, Matrix.one_apply, diagonal_apply] <;> norm_num

/-- **Two terms**: `1 − i Z ⊗ Z = 1 ⊗ 1 + (−i Z) ⊗ Z`. -/
theorem ising_schmidt : 1 - I • zz = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((-I) • pauli 2) ⊗ₖ pauli 2 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [zz, pauli, kroneckerMap_apply, Matrix.one_apply] <;> ring

/-- **The coupling costs one wire** as a gate of the circuits. -/
theorem ising_cost {S : Type} [DecidableEq S] {n : ℕ} (W : Finset S → ℝ) (σ : Fin n → S) (j k : Fin n) :
    RH.CircuitPrice.cost W σ [(.two j k 2 ![1, (-I) • rZ] ![1, rZ] : RH.CircuitPrice.Gate n ℂ)] = W {σ j, σ k} * Real.log 2 := by
  simp [RH.CircuitPrice.cost, RH.CircuitPrice.Gate.cost]

/-! ## 3. The same coupling in Lee–Yang's Ising model -/

/-- The spin of a bit: `σ(0) = 1`, `σ(1) = −1`. -/
def spinOf : Fin 2 → ℂ := ![1, -1]

/-- **`Z ⊗ Z` is diagonal with the products of the spins.** -/
theorem zz_diag : zz = diagonal fun p => spinOf p.1 * spinOf p.2 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [zz, spinOf, pauli, kroneckerMap_apply, diagonal_apply, Prod.ext_iff]

/-- The coupling `J` between two spins. -/
def pairJ (J : ℝ) : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else J

theorem isingZ_two (J β : ℝ) (z : Fin 2 → ℂ) :
    RH.Ruelle.NSpinFull.isingZ 2 (pairJ J) β z =
      1 + z 0 * ↑(Real.exp (-2 * β * J)) + z 1 * ↑(Real.exp (-2 * β * J)) + z 0 * z 1 := by
  unfold RH.Ruelle.NSpinFull.isingZ pairJ
  rw [show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide)]
  simp only [Finset.sum_singleton]
  rw [show (Finset.univ : Finset (Fin 2)) \ {0} = {1} by decide, show (Finset.univ : Finset (Fin 2)) \ {1} = {0} by decide,
    show (Finset.univ : Finset (Fin 2)) \ {0, 1} = ∅ by decide]
  simp
  ring

/-- The fugacity of a configuration: `z_k` on each raised spin. -/
def fug (z : Fin 2 → ℂ) (p : Fin 2 × Fin 2) : ℂ := (if p.1 = 1 then z 0 else 1) * (if p.2 = 1 then z 1 else 1)

/-- **Lee–Yang's two-spin partition function is the trace of the coupling's Boltzmann operator** `e^{βJ Z ⊗ Z}` with fugacities. -/
theorem ising_two_spins (J β : ℝ) (z : Fin 2 → ℂ) :
    RH.Ruelle.NSpinFull.isingZ 2 (pairJ J) β z =
      Complex.exp (-(β * J)) * ∑ p : Fin 2 × Fin 2, fug z p * Complex.exp (β * J * zz p p) := by
  rw [isingZ_two, zz_diag]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, fug, diagonal_apply_eq, spinOf]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  norm_num
  have e1 : Complex.exp (-(↑β * ↑J)) * Complex.exp (↑β * ↑J) = 1 := by rw [← Complex.exp_add]; simp
  have e2 : Complex.exp (-(↑β * ↑J)) * Complex.exp (-(↑β * ↑J)) = ↑(Real.exp (-2 * β * J)) := by
    rw [← Complex.exp_add, Complex.ofReal_exp]; congr 1; push_cast; ring
  have e3 : Complex.exp (-(2 * ↑β * ↑J)) = ↑(Real.exp (-2 * β * J)) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  linear_combination (-(z 0) - z 1) * e2 - (1 + z 0 * z 1) * e1 + (z 0 + z 1) * e3

/-- **The zeros of the coupling's partition function lie on the circle** (Lee–Yang, `RH.HeckeLeeYang.leeYang_circle`). -/
theorem coupled_leeYang {J β : ℝ} (hJ : 0 ≤ J) (hβ : 0 < β) {z : ℂ}
    (h0 : RH.Ruelle.NSpinFull.isingZ 2 (pairJ J) β (fun _ => z) = 0) : ‖z‖ = 1 := by
  have hf : RH.HeckeLeeYang.flux (fun _ => (1 : ℝ)) (pairJ J) = pairJ J := by
    funext i j; simp [RH.HeckeLeeYang.flux]
  have hB : ∀ i j, 0 ≤ pairJ J i j := by
    intro i j; unfold pairJ; split_ifs
    · exact le_rfl
    · exact hJ
  have hsym : ∀ i j, (fun _ => (1 : ℝ)) i * pairJ J i j = (fun _ => (1 : ℝ)) j * pairJ J j i := by
    intro i j
    simp only [one_mul]
    unfold pairJ
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  refine RH.HeckeLeeYang.leeYang_circle (m := fun _ => (1 : ℝ)) (B := pairJ J) (fun _ => zero_le_one) hB hsym hβ ?_
  rw [hf]; exact h0

/-- **At imaginary `β` the Boltzmann weights are the quarter-turn gate**: `e^{−iπ/4 σσ'} = (1 − i σσ')/√2`. -/
theorem boltzmann_imaginary (p : Fin 2 × Fin 2) :
    Complex.exp (-((π / 4 : ℝ) : ℂ) * I * zz p p) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - I * zz p p) := by
  have hs : zz p p = 1 ∨ zz p p = -1 := by
    rw [zz_diag, diagonal_apply_eq]
    obtain ⟨a, b⟩ := p
    fin_cases a <;> fin_cases b <;> simp [spinOf]
  rcases hs with h | h <;> rw [h]
  · rw [show -((π / 4 : ℝ) : ℂ) * I * 1 = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  · rw [show -((π / 4 : ℝ) : ℂ) * I * -1 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring

end RH.SpinningTop.Qubit
