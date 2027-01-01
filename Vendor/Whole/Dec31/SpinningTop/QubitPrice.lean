import Vendor.Whole.Dec31.SpinningTop.QubitHurwitz
import Vendor.Whole.Dec29.CircuitPrice.Gates

/-!
# The racket's gates are free; two rackets are entangled by the controlled half-turn, for one wire

Tom, 2026-12-31: "do we have our own circuits stuff", "Yes, join it to the circuit price".

`RH.CircuitPrice` puts OpenAI's prices of tensors at points, the prices of the tree's proof of RH, on states of `n` qubits and on
circuits: a layer of one-qubit gates with integral entries never raises a price (`price_layer_le`), a two-qubit gate costs one
wire (`price_two_le`), and the Bell pair costs exactly one (`bell_attains`). Here the qubit is the racket's (`QubitAxes.lean`).

* **The racket's gates** over any field `K` with `i² = −1`: the half-turns `X`, `Y`, `Z`, the Hadamard `H` and the phase gate `S`
  (`RacketGate`). Over `ℂ` with `i = I` they are `QubitAxes`' matrices (`racket_is_qubitAxes`); `X` is the circuits' `pauliX`
  and `H` their `hadamard`.
* **`racket_entry_le`**: at every absolute value of `K` their entries have size at most `1` (`|i| = 1` from `i² = −1`), so
  **`racket_layer_free`**: a layer of the racket's gates never raises any price (`price_layer_le`), and **`racket_circuit_free`**:
  a circuit of such layers costs nothing and never raises a price (`price_run_le`). Relabelling the axes, half-turns and Clifford
  gates, is free.
* **`racket_no_bell`**: so the racket's gates alone never entangle two rackets at distinct points (`no_bell_from_layers`).
* **Two rackets.** The controlled NOT of the circuits is the **controlled half-turn** `|0⟩⟨0| ⊗ 1 + |1⟩⟨1| ⊗ X` of two rackets
  (`cnot_is_controlled_halfTurn`), and the circuit's Hadamard layer is a layer of racket gates (`hadamardOn_racket`). Together
  they make the Bell pair (`run_bell`) at a price of exactly one wire (**`two_rackets_bell`**, from `bell_attains`), and on the
  plane every circuit that makes it has length at least `log 2` times the distance between the rackets (`bell_needs_length`).

**What it teaches.** In the price that runs the tree's proof of RH, one racket is free: its half-turns, the renaming of its axes
and its Clifford gates cost nothing. What costs is coupling two rackets, and the coupling that makes them one entangled pair is
the controlled half-turn, the flip of one racket conditioned on the other, at a price of exactly one wire.

**Not here.** A mechanical coupling of two tops whose motion is the controlled half-turn; the two-qubit gate is taken from the
circuits, not derived from Euler's equations.

**Triviality check.** `racket_entry_le` is `|±1| = |±i| = 1`; the rest applies the circuits' theorems by name. The content is in
`CircuitPrice` (`price_layer_le`, `bell_attains`, `bell_needs_length`); what is new is that the racket's gates satisfy their
hypotheses and that their entangling gate is the racket's controlled half-turn.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinningTop.Qubit

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor RH.OpenAIERH.Tensor RH.CircuitPrice

variable {S K : Type} [Field K] {n : ℕ}

/-! ## 1. The racket's gates over a field -/

/-- The half-turn `X`. -/
def rX : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 0]
/-- The half-turn `Y`. -/
def rY (i : K) : Matrix (Fin 2) (Fin 2) K := !![0, -i; i, 0]
/-- The half-turn `Z`. -/
def rZ : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, -1]
/-- The phase gate `S`. -/
def rS (i : K) : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, i]

/-- The racket's one-qubit gates: the identity, the three half-turns, the Hadamard and the phase gate. -/
def RacketGate (i : K) (g : Matrix (Fin 2) (Fin 2) K) : Prop :=
  g = 1 ∨ g = rX ∨ g = rY i ∨ g = rZ ∨ g = hadamard ∨ g = rS i

theorem rX_eq_pauliX : (rX : Matrix (Fin 2) (Fin 2) K) = pauliX := rfl

/-- **Over `ℂ` these are `QubitAxes`' matrices.** -/
theorem racket_is_qubitAxes :
    pauli 0 = rX ∧ pauli 1 = rY Complex.I ∧ pauli 2 = rZ ∧ sGate = rS Complex.I ∧ had = hadamard := by
  refine ⟨?_, ?_, ?_, ?_, had_eq_circuit⟩ <;>
    (ext a b; fin_cases a <;> fin_cases b <;> simp [pauli, rX, rY, rZ, rS, sGate])

/-! ## 2. Free at every place -/

theorem abs_i {v : AbsoluteValue K ℝ} {i : K} (hi : i ^ 2 = -1) : v i = 1 := by
  have h : v i * v i = 1 := by rw [← v.map_mul, ← sq, hi, v.map_neg, v.map_one]
  have h0 := v.nonneg i
  nlinarith

/-- **The racket's gates have entries of size at most `1` at every absolute value.** -/
theorem racket_entry_le (v : AbsoluteValue K ℝ) {i : K} (hi : i ^ 2 = -1) {g : Matrix (Fin 2) (Fin 2) K}
    (hg : RacketGate i g) (a b : Fin 2) : v (g a b) ≤ 1 := by
  have hI := abs_i (v := v) hi
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases a <;> fin_cases b <;>
    simp [rX, rY, rZ, rS, hadamard, Matrix.one_apply, hI, AbsoluteValue.map_neg]

/-- **A layer of the racket's gates never raises a price.** -/
theorem racket_layer_free {v : AbsoluteValue K ℝ} (P : FlexPrice S v) (σ : Fin n → S) {i : K} (hi : i ^ 2 = -1)
    (g : Fin n → Matrix (Fin 2) (Fin 2) K) (hg : ∀ q, RacketGate i (g q)) (T : Cube n → K) :
    P.val (cubeLayout σ) (RH.CircuitPrice.act (RH.CircuitPrice.layer g) T) ≤ P.val (cubeLayout σ) T :=
  price_layer_le P σ g (fun q a b => racket_entry_le v hi (hg q) a b) T

theorem cost_layers [DecidableEq S] (W : Finset S → ℝ) (σ : Fin n → S) (C : List (Gate n K))
    (hC : ∀ g ∈ C, ∃ l, g = .layer l) : cost W σ C = 0 := by
  unfold cost
  rw [List.sum_eq_zero]
  intro x hx
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  obtain ⟨l, rfl⟩ := hC g hg
  rfl

/-- **A circuit of the racket's gates costs nothing and never raises a price.** -/
theorem racket_circuit_free {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} [DecidableEq S] (P : Price W v) (σ : Fin n → S)
    {i : K} (hi : i ^ 2 = -1) (C : List (Gate n K)) (hC : ∀ g ∈ C, ∃ l, g = .layer l ∧ ∀ q, RacketGate i (l q))
    (T : Cube n → K) :
    cost W σ C = 0 ∧ P.val (cubeLayout σ) (run C T) ≤ P.val (cubeLayout σ) T := by
  have h0 := cost_layers W σ C fun g hg => (hC g hg).imp fun _ h => h.1
  refine ⟨h0, ?_⟩
  have h := price_run_le P σ C (fun g hg => ?_) T
  · rwa [h0, WithBot.coe_zero, add_zero] at h
  · obtain ⟨l, rfl, hl⟩ := hC g hg
    exact fun q a b => racket_entry_le v hi (hl q) a b

/-- **The racket's gates alone never entangle two rackets at distinct points.** -/
theorem racket_no_bell [DecidableEq Plane] (σ : Fin n → Plane) {j k : Fin n} (hjk : j ≠ k) (hσ : σ j ≠ σ k)
    {i : ℚ} (C : List (Gate n ℚ)) (hC : ∀ g ∈ C, ∃ l, g = .layer l ∧ ∀ q, RacketGate i (l q)) :
    run C (vacuum : Cube n → ℚ) ≠ bell j k :=
  no_bell_from_layers σ hjk hσ C fun g hg => (hC g hg).imp fun _ h => h.1

/-! ## 3. Two rackets: the controlled half-turn -/

/-- **The controlled NOT is the controlled half-turn** `|0⟩⟨0| ⊗ 1 + |1⟩⟨1| ⊗ X` of two rackets. -/
theorem cnot_is_controlled_halfTurn (j k : Fin n) :
    (cnot j k : Gate n K) = .two j k 2 ![proj0, proj1] ![1, rX] := rfl

/-- The circuit's Hadamard on qubit `j` is a layer of the racket's gates. -/
theorem hadamardOn_racket (j : Fin n) (i : K) :
    ∃ l, (hadamardOn j : Gate n K) = .layer l ∧ ∀ q, RacketGate i (l q) := by
  refine ⟨_, rfl, fun q => ?_⟩
  by_cases h : q = j
  · simp only [h, if_true]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · simp only [h, if_false]; exact Or.inl rfl

/-- **Two rackets are entangled by the controlled half-turn, for exactly one wire.** The racket's Hadamard on `j`, then the
controlled half-turn from `j` to `k`, make the Bell pair from the vacuum; the circuit costs one wire `W {σ j, σ k} · log 2`,
and the price of the pair is exactly that. -/
theorem two_rackets_bell {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} [DecidableEq S] (P : Price W v) (σ : Fin n → S)
    {j k : Fin n} (hjk : j ≠ k) :
    run [hadamardOn j, .two j k 2 ![proj0, proj1] ![1, rX]] (vacuum : Cube n → K) = bell j k ∧
      cost W σ [(hadamardOn j : Gate n K), .two j k 2 ![proj0, proj1] ![1, rX]] = W {σ j, σ k} * Real.log 2 ∧
      P.val (cubeLayout σ) (bell j k) = ((W {σ j, σ k} * Real.log 2 : ℝ) : WithBot ℝ) := by
  obtain ⟨hc, hp⟩ := bell_attains P σ (K := K) hjk
  refine ⟨run_bell hjk, hc, ?_⟩
  rw [← hc, ← hp, run_bell hjk]

end RH.SpinningTop.Qubit
