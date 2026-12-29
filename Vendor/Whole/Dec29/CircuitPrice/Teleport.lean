import Vendor.Whole.Dec29.CircuitPrice.UnitarySwap

/-!
# Teleportation: the unitary swap's correction moves any qubit to `c`, for one Bell pair and a two-bit wire

Tom, 2026-12-29: "Teleportation", "Same correction teleports any qubit to c's site: one Bell pair plus a two-bit wire".

The circuit is `unitarySwap q b' c` itself: a controlled NOT from `q` to `b'` and the Hadamard gate on `q` at the site of `q` and `b'`,
then `X^{b'}` and `Z^{q}` on `c`. Its input is any state `ψ` of the qubits other than `b'`, `c` (so `q` may be entangled with all of them),
beside a Bell pair on `b'`, `c`.

* **`run_teleport`**: for every `ψ`, the circuit leaves `ψ` with qubit `q`'s value read at `c`, and `q`, `b'` in `|+⟩|+⟩`. Every coefficient
  of `ψ` is carried over exactly (`tele_step_cnot`, `tele_step_hadamard`, `tele_step_x`, `tele_step_z`).
* **`price_bellInd`**: a Bell pair on `b'`, `c` with every other qubit free costs at most the one-bit wire between them.
  **`val_mul_le`**: a pointwise product costs at most the sum (a pull along the diagonal).
* **`price_teleport`**: for every price at which the gates are integral, with `q` and `b'` at one site `s`, the teleported state costs at
  most `ψ`'s price plus `W {s, σ c} · log 2` (the Bell pair) plus `W {s, σ c} · log 4` (the correction wire): one Bell pair and a two-bit
  wire, `3 W {s, σ c} log 2` in all.

**Triviality check.** The content is `run_teleport`: four computations with `ψ` arbitrary, each reading `ψ` at the right moved argument
(`clear2` and its `upd` laws). The price bound composes `price_run_le`, `val_mul_le`, `price_bellInd` and `unitary_swap_cost_site`.

**Not here.** That a direct move costs less: carrying `q` to `c`'s site along one identity wire would cost `W {s, σ c} log 2`, a third of
teleportation's resources; this is not proved here. Teleportation spends three bits of wire because it is the unitary form of measuring and
sending two classical bits, which this model, with no measurement, has to pay as a wire.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CircuitPrice

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor RH.OpenAIERH.Tensor
open Finset

variable {S K : Type} [Field K] {n : ℕ}

/-! ## 1. A pointwise product costs at most the sum -/

/-- **A pointwise product of two tensors on one layout costs at most the sum of their prices**: it is their tensor product read on the
diagonal. -/
theorem val_mul_le {v : AbsoluteValue K ℝ} (P : FlexPrice S v) {X : Type} [Finite X] (L : Layout S X) (T U : X → K) :
    P.val L (fun x => T x * U x) ≤ P.val L T + P.val L U := by
  rw [← P.val_tmul]
  exact P.val_le_of_pull (f := fun x => (x, x)) (fun _ _ _ h => ⟨h, h⟩) (fun _ => rfl)

/-! ## 2. The states -/

section Tele

variable {q b' c : Fin n}

/-- The qubits `b'` and `c` set to `0`. -/
def clear2 (b' c : Fin n) (z : Cube n) : Cube n := Function.update (Function.update z b' 0) c 0

/-- The Bell pair on `b'`, `c`, every other qubit free. -/
def bellInd (b' c : Fin n) (z : Cube n) : K := if z b' = z c then 1 else 0

/-- **The input**: any state `ψ` of the qubits other than `b'`, `c`, beside the Bell pair on `b'`, `c`. -/
def teleIn (b' c : Fin n) (ψ : Cube n → K) (z : Cube n) : K := ψ (clear2 b' c z) * bellInd b' c z

def tele1 (q b' c : Fin n) (ψ : Cube n → K) (z : Cube n) : K := if z b' + z q = z c then ψ (clear2 b' c z) else 0

def tele2 (q b' c : Fin n) (ψ : Cube n → K) (z : Cube n) : K :=
  (-1) ^ ((z q).val * (z c + z b').val) * ψ (Function.update (clear2 b' c z) q (z c + z b'))

def tele3 (q b' c : Fin n) (ψ : Cube n → K) (z : Cube n) : K :=
  (-1) ^ ((z q).val * (z c).val) * ψ (Function.update (clear2 b' c z) q (z c))

/-- **The output**: `ψ` with qubit `q`'s value read at `c`; `q` and `b'` free (`|+⟩|+⟩`). -/
def teleOut (q b' c : Fin n) (ψ : Cube n → K) (z : Cube n) : K := ψ (Function.update (clear2 b' c z) q (z c))

/-- **A Bell pair with every other qubit free costs at most the one-bit wire between its two sites**: it is the wire, tensored with the
free qubits, read along `z ↦ ((z b', z c), z)`. -/
theorem price_bellInd {v : AbsoluteValue K ℝ} (P : FlexPrice S v) (σ : Fin n → S) :
    P.val (cubeLayout σ) (bellInd b' c) ≤ P.val (Layout.wire (σ b') (σ c) (Fin 2)) (wire (Fin 2) K) := by
  have h := P.val_le_of_pull (L := (Layout.wire (σ b') (σ c) (Fin 2)).prod (cubeLayout σ))
    (M := cubeLayout σ) (T := tmul (wire (Fin 2) K) (fun _ => 1)) (U := bellInd b' c)
    (f := fun z => ((z b', z c), z)) (fun s z z' hz => ⟨⟨fun hs => hz b' hs, fun hs => hz c hs⟩, hz⟩)
    (fun z => by by_cases h : z b' = z c <;> simp [bellInd, tmul_apply, wire, h])
  rwa [P.val_tmul, P.val_one, add_zero] at h

variable (hqb' : q ≠ b') (hqc : q ≠ c) (hb'c : b' ≠ c)
include hqb' hqc hb'c

theorem clear2_upd_qb' (z : Cube n) (u w : Fin 2) :
    clear2 b' c (upd z q b' u w) = Function.update (clear2 b' c z) q u := by
  funext i
  by_cases h1 : i = c
  · subst h1; simp [clear2, upd, Ne.symm hqc]
  · by_cases h2 : i = b'
    · subst h2; simp [clear2, upd, h1, Ne.symm hqb']
    · by_cases h3 : i = q
      · subst h3; simp [clear2, upd, h1, h2]
      · simp [clear2, upd, h1, h2, h3]

theorem clear2_update_q (z : Cube n) (u : Fin 2) :
    clear2 b' c (Function.update z q u) = Function.update (clear2 b' c z) q u := by
  funext i
  by_cases h1 : i = c
  · subst h1; simp [clear2, Ne.symm hqc]
  · by_cases h2 : i = b'
    · subst h2; simp [clear2, h1, Ne.symm hqb']
    · by_cases h3 : i = q
      · subst h3; simp [clear2, h1, h2]
      · simp [clear2, h1, h2, h3]

theorem clear2_upd_b'c (z : Cube n) (u w : Fin 2) : clear2 b' c (upd z b' c u w) = clear2 b' c z := by
  funext i
  by_cases h1 : i = c
  · subst h1; simp [clear2, upd]
  · by_cases h2 : i = b'
    · subst h2; simp [clear2, upd, h1]
    · simp [clear2, upd, h1, h2]

theorem clear2_upd_qc (z : Cube n) (u w : Fin 2) :
    clear2 b' c (upd z q c u w) = Function.update (clear2 b' c z) q u := by
  funext i
  by_cases h1 : i = c
  · subst h1; simp [clear2, upd, Ne.symm hqc]
  · by_cases h2 : i = b'
    · subst h2; simp [clear2, upd, h1, Ne.symm hqb']
    · by_cases h3 : i = q
      · subst h3; simp [clear2, upd, h1, h2]
      · simp [clear2, upd, h1, h2, h3]

theorem update_clear2_self (z : Cube n) : Function.update (clear2 b' c z) q (z q) = clear2 b' c z := by
  funext i
  by_cases h3 : i = q
  · subst h3; simp [clear2, hqb', hqc]
  · simp [h3]

theorem teleIn_upd (ψ : Cube n → K) (z : Cube n) (u w : Fin 2) :
    teleIn b' c ψ (upd z q b' u w) = ψ (Function.update (clear2 b' c z) q u) * (if w = z c then 1 else 0) := by
  rw [teleIn, bellInd, clear2_upd_qb' hqb' hqc hb'c, upd_right, upd_other (Ne.symm hqc) (Ne.symm hb'c)]

theorem tele1_update (ψ : Cube n → K) (z : Cube n) (u : Fin 2) :
    tele1 q b' c ψ (Function.update z q u) =
      if z b' + u = z c then ψ (Function.update (clear2 b' c z) q u) else 0 := by
  rw [tele1, clear2_update_q hqb' hqc hb'c, Function.update_self, Function.update_of_ne (Ne.symm hqb'),
    Function.update_of_ne (Ne.symm hqc)]

theorem tele2_upd (ψ : Cube n → K) (z : Cube n) (u w : Fin 2) :
    tele2 q b' c ψ (upd z b' c u w) = (-1) ^ ((z q).val * (w + u).val) * ψ (Function.update (clear2 b' c z) q (w + u)) := by
  rw [tele2, clear2_upd_b'c hqb' hqc hb'c, upd_other hqb' hqc, upd_right, upd_left hb'c]

theorem tele3_upd (ψ : Cube n → K) (z : Cube n) (u w : Fin 2) :
    tele3 q b' c ψ (upd z q c u w) = (-1) ^ (u.val * w.val) * ψ (Function.update (clear2 b' c z) q w) := by
  rw [tele3, clear2_upd_qc hqb' hqc hb'c, upd_left hqc, upd_right, Function.update_idem]

/-! ## 3. The four steps -/

theorem tele_step_cnot (ψ : Cube n → K) : act (cnot q b' : Gate n K).kernel (teleIn b' c ψ) = tele1 q b' c ψ := by
  funext z
  change act (two q b' ![proj0, proj1] ![1, pauliX]) _ z = _
  rw [act_two_apply hqb']
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, teleIn_upd hqb' hqc hb'c, tele1]
  have e0 : ∀ u, z q = u → Function.update (clear2 b' c z) q u = clear2 b' c z :=
    fun u h => h ▸ update_clear2_self hqb' hqc hb'c z
  rcases fin2_cases (z q) with h1 | h1 <;> rcases fin2_cases (z b') with h2 | h2 <;>
    rcases fin2_cases (z c) with h3 | h3 <;> simp [h1, h2, h3, e0 _ h1, proj0, proj1, pauliX]

theorem tele_step_hadamard (ψ : Cube n → K) : act (hadamardOn q : Gate n K).kernel (tele1 q b' c ψ) = tele2 q b' c ψ := by
  funext z
  rw [act_hadamardOn_apply]
  simp only [Fin.sum_univ_two, tele1_update hqb' hqc hb'c, tele2, hadamard_apply]
  rcases fin2_cases (z q) with h1 | h1 <;> rcases fin2_cases (z b') with h2 | h2 <;>
    rcases fin2_cases (z c) with h3 | h3 <;> simp [h1, h2, h3]

theorem tele_step_x (ψ : Cube n → K) : act (cnot b' c : Gate n K).kernel (tele2 q b' c ψ) = tele3 q b' c ψ := by
  funext z
  change act (two b' c ![proj0, proj1] ![1, pauliX]) _ z = _
  rw [act_two_apply hb'c]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, tele2_upd hqb' hqc hb'c, tele3]
  rcases fin2_cases (z q) with h1 | h1 <;> rcases fin2_cases (z b') with h2 | h2 <;>
    rcases fin2_cases (z c) with h3 | h3 <;> simp [h1, h2, h3, proj0, proj1, pauliX]

theorem tele_step_z (ψ : Cube n → K) : act (cz q c : Gate n K).kernel (tele3 q b' c ψ) = teleOut q b' c ψ := by
  funext z
  change act (two q c ![proj0, proj1] ![1, pauliZ]) _ z = _
  rw [act_two_apply hqc]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, tele3_upd hqb' hqc hb'c, teleOut]
  rcases fin2_cases (z q) with h1 | h1 <;> rcases fin2_cases (z c) with h3 | h3 <;>
    simp [h1, h3, proj0, proj1, pauliZ]

/-- **Teleportation**: the unitary swap's circuit moves any qubit `q`, with whatever it is entangled with, to `c`, using the Bell pair on
`b'`, `c`. -/
theorem run_teleport (ψ : Cube n → K) : run (unitarySwap q b' c) (teleIn b' c ψ) = teleOut q b' c ψ := by
  simp only [unitarySwap, run]
  rw [tele_step_cnot hqb' hqc hb'c, tele_step_hadamard hqb' hqc hb'c, tele_step_x hqb' hqc hb'c,
    tele_step_z hqb' hqc hb'c]

end Tele

/-! ## 4. The price: one Bell pair and a two-bit wire -/

section Price

variable {q b' c : Fin n} (hqb' : q ≠ b') (hqc : q ≠ c) (hb'c : b' ≠ c)
include hqb' hqc hb'c

/-- **Teleportation costs one Bell pair and a two-bit wire.** For every price at which the gates are integral, with `q` and `b'` at one site
`s`, the teleported state costs at most `ψ`'s price plus the Bell pair `W {s, σ c} log 2` plus the correction wire `W {s, σ c} log 4`. -/
theorem price_teleport {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} [DecidableEq S] (P : Price W v) (σ : Fin n → S)
    (hs : σ q = σ b') (ψ : Cube n → K) :
    P.val (cubeLayout σ) (teleOut q b' c ψ) ≤
      P.val (cubeLayout σ) (fun z => ψ (clear2 b' c z)) +
        ((W {σ q, σ c} * Real.log 2 + W {σ q, σ c} * Real.log 4 : ℝ) : WithBot ℝ) := by
  have h1 := price_run_le P σ (unitarySwap q b' c) (unitarySwap_integral q b' c) (teleIn b' c ψ)
  rw [run_teleport hqb' hqc hb'c, unitary_swap_cost_site P σ hs] at h1
  have h2 := val_mul_le P.toFlexPrice (cubeLayout σ) (fun z => ψ (clear2 b' c z)) (bellInd b' c)
  have h3 := price_bellInd (b' := b') (c := c) P.toFlexPrice σ
  rw [Price.val_wire, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_ofNat, ← hs] at h3
  calc P.val (cubeLayout σ) (teleOut q b' c ψ)
      ≤ P.val (cubeLayout σ) (teleIn b' c ψ) + ((W {σ q, σ c} * Real.log 4 : ℝ) : WithBot ℝ) := h1
    _ ≤ (P.val (cubeLayout σ) (fun z => ψ (clear2 b' c z)) + P.val (cubeLayout σ) (bellInd b' c)) +
          ((W {σ q, σ c} * Real.log 4 : ℝ) : WithBot ℝ) := by gcongr; exact h2
    _ ≤ (P.val (cubeLayout σ) (fun z => ψ (clear2 b' c z)) + ((W {σ q, σ c} * Real.log 2 : ℝ) : WithBot ℝ)) +
          ((W {σ q, σ c} * Real.log 4 : ℝ) : WithBot ℝ) := by gcongr
    _ = _ := by rw [add_assoc, ← WithBot.coe_add]

/-- The same, in bits: one Bell pair and a two-bit wire are `3 W {s, σ c} log 2`. -/
theorem price_teleport_three {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} [DecidableEq S] (P : Price W v) (σ : Fin n → S)
    (hs : σ q = σ b') (ψ : Cube n → K) :
    P.val (cubeLayout σ) (teleOut q b' c ψ) ≤
      P.val (cubeLayout σ) (fun z => ψ (clear2 b' c z)) + ((3 * (W {σ q, σ c} * Real.log 2) : ℝ) : WithBot ℝ) := by
  have h := price_teleport hqb' hqc hb'c P σ hs ψ
  have e : W {σ q, σ c} * Real.log 2 + W {σ q, σ c} * Real.log 4 = 3 * (W {σ q, σ c} * Real.log 2) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rwa [e] at h

end Price

end RH.CircuitPrice
