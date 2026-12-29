import Vendor.Whole.Dec29.CircuitPrice.Pairs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Wire

/-!
# Entanglement swapping as a circuit: two pairs that meet at a site give the long pair, at no cost

Tom, 2026-12-29: "Swapping as a circuit", "State wire_triangle on qubits: two pairs meeting at a site give the long pair at no cost".

OpenAI's `FlexPrice.wire_triangle` (`Price/Envelope/Wire`, in the import cone of `RH.riemann_hypothesis`) says a wire `a–c` costs at
most `a–b` plus `b–c`. Its proof contracts the two ends that meet at `b` against each other. On qubits that contraction is a gate:
`swapGate b b' = Σ_r |0⟩⟨r| ⊗ |0⟩⟨r|` on qubits `b`, `b'`, which projects them onto the Bell pair and leaves `|00⟩`.

* **`run_swap`**: the gate takes the two Bell pairs `(a, b)`, `(b', c)` to the Bell pair `(a, c)`.
* **`val_wire_self`**, **`swap_free`**: a wire inside one site costs nothing for every price, so when `b` and `b'` sit at one site the
  gate raises no price; **`swap_cost`**: its cost in `price_run_le` is `W {σ b, σ b'} · log 2`, `0` at one site.
* **`price_swap`**: for every price, the long pair costs at most the two short ones, `val(a–c) ≤ val(a–b) + val(b–c)`.
* **`wire_triangle_of_swap`**: so, for every price and any three sites, OpenAI's `wire_triangle` at one bit, derived from the circuit;
  **`wire_triangle_openai`** proves the same statement from OpenAI's lemma: the two are one statement.

**Triviality check.** `run_swap` is a computation over the four values of the two middle qubits, and it is where the content is: the
projection onto one Bell outcome leaves exactly the long pair. `price_swap` then follows from `price_two_le`, `price_bells` and
`price_bell`. That it is OpenAI's lemma is the check that the circuit is their contraction.

**Not here.** The swap is the projected one: `swapGate` keeps one of the four outcomes of a Bell measurement, it is not unitary, and
there is no measurement or classical message in this model. The other three outcomes, corrected by a Pauli gate at `c`, would need a gate
between the site of `b` and the site of `c`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CircuitPrice

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor RH.OpenAIERH.Tensor
open Finset

variable {S K : Type} [Field K] {n : ℕ}

/-! ## 1. A wire inside one site is free -/

/-- **A wire whose two ends sit at one site costs nothing**, for every price: the tensor lives at that site. -/
theorem val_wire_self {v : AbsoluteValue K ℝ} (P : FlexPrice S v) (s : S) (X : Type) [Fintype X] [Nonempty X] :
    P.val (Layout.wire s s X) (wire X K) = 0 := by
  classical
  have hat : (Layout.wire s s X).At s (wire X K) := by
    intro p q h
    have h1 : p.1 = q.1 := h.1 rfl
    have h2 : p.2 = q.2 := h.2 rfl
    rw [show p = q from Prod.ext h1 h2]
  let x : X := Classical.arbitrary X
  have hx : ∀ y, v (wire X K y) ≤ v (wire X K (x, x)) := by
    intro y
    simp only [wire]
    split_ifs <;> simp
  rw [P.val_pure hat.pure (x, x) hx]
  simp [wire, logBot]

/-! ## 2. The gate -/

/-- `|0⟩⟨r|`. -/
def ketZeroBra (r : Fin 2) : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j => if i = 0 ∧ j = r then 1 else 0

/-- **The swap**: `Σ_r |0⟩⟨r| ⊗ |0⟩⟨r|` on qubits `b`, `b'`, the projection of the two onto the Bell pair, leaving `|00⟩`. -/
def swapGate (b b' : Fin n) : Gate n K := .two b b' 2 (fun r => ketZeroBra r) (fun r => ketZeroBra r)

theorem swapGate_integral {v : AbsoluteValue K ℝ} (b b' : Fin n) : (swapGate b b' : Gate n K).Integral v := by
  refine ⟨fun r i j => ?_, fun r i j => ?_⟩ <;>
  · simp only [ketZeroBra, Matrix.of_apply]
    split_ifs <;> simp

/-- The cost of the swap in `price_run_le`. -/
theorem swap_cost [DecidableEq S] (W : Finset S → ℝ) (σ : Fin n → S) (b b' : Fin n) :
    cost W σ [(swapGate b b' : Gate n K)] = W {σ b, σ b'} * Real.log 2 := by
  simp [cost, Gate.cost, swapGate]

/-- **At one site the swap costs nothing.** -/
theorem swap_cost_zero {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} [DecidableEq S] (P : Price W v) (σ : Fin n → S)
    {b b' : Fin n} (hs : σ b = σ b') : cost W σ [(swapGate b b' : Gate n K)] = 0 := by
  rw [swap_cost, hs, Finset.pair_eq_singleton, P.width_singleton, zero_mul]

/-! ## 3. Two pairs to one -/

section Four

variable {a b b' c : Fin n}

/-- The two pairs `(a, b)` and `(b', c)`. -/
def swapPairs (h : Function.Injective (Sum.elim ![a, b'] ![b, c])) : Pairs n 2 := ⟨![a, b'], ![b, c], h⟩

/-- Every qubit other than the four is `0`. -/
def Rest (a b b' c : Fin n) (z : Cube n) : Prop := ∀ q, q ≠ a → q ≠ b → q ≠ b' → q ≠ c → z q = 0

instance (a b b' c : Fin n) (z : Cube n) : Decidable (Rest a b b' c z) := by unfold Rest; infer_instance

variable (hab : a ≠ b) (hab' : a ≠ b') (hac : a ≠ c) (hbb' : b ≠ b') (hbc : b ≠ c) (hb'c : b' ≠ c)
include hab hab' hac hbb' hbc hb'c

theorem swap_inj : Function.Injective (Sum.elim ![a, b'] ![b, c]) := by
  intro x y h
  rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp_all [eq_comm]

theorem bells_upd (z : Cube n) (u w : Fin 2) :
    ((swapPairs (swap_inj hab hab' hac hbb' hbc hb'c)).bells (upd z b b' u w) : K) =
      if z a = u ∧ w = z c ∧ Rest a b b' c z then 1 else 0 := by
  have ya : upd z b b' u w a = z a := upd_other hab hab' z u w
  have yb : upd z b b' u w b = u := upd_left hbb' z u w
  have yb' : upd z b b' u w b' = w := upd_right z b b' u w
  have yc : upd z b b' u w c = z c := upd_other (Ne.symm hbc) (Ne.symm hb'c) z u w
  have e : ((∀ i, upd z b b' u w (![a, b'] i) = upd z b b' u w (![b, c] i)) ∧
      ∀ q, (∀ i, q ≠ ![a, b'] i ∧ q ≠ ![b, c] i) → upd z b b' u w q = 0) ↔
      (z a = u ∧ w = z c ∧ Rest a b b' c z) := by
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ya, yb, yb', yc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, fun q qa qb qb' qc => ?_⟩
      have := h3 q ⟨⟨qa, qb⟩, ⟨qb', qc⟩⟩
      rwa [upd_other qb qb'] at this
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, fun q hq => ?_⟩
      rw [upd_other hq.1.2 hq.2.1]
      exact h3 q hq.1.1 hq.1.2 hq.2.1 hq.2.2
  rw [Pairs.bells]
  change (if (∀ i, upd z b b' u w (![a, b'] i) = upd z b b' u w (![b, c] i)) ∧
      ∀ q, (∀ i, q ≠ ![a, b'] i ∧ q ≠ ![b, c] i) → upd z b b' u w q = 0 then (1 : K) else 0) = _
  by_cases h : z a = u ∧ w = z c ∧ Rest a b b' c z
  · rw [if_pos (e.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (e.mp h')), if_neg h]

theorem bell_ac (z : Cube n) :
    (bell a c z : K) = if z a = z c ∧ z b = 0 ∧ z b' = 0 ∧ Rest a b b' c z then 1 else 0 := by
  have e : (z a = z c ∧ ∀ i, i ≠ a → i ≠ c → z i = 0) ↔ (z a = z c ∧ z b = 0 ∧ z b' = 0 ∧ Rest a b b' c z) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2 b (Ne.symm hab) hbc, h2 b' (Ne.symm hab') hb'c, fun q qa qb qb' qc => h2 q qa qc⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, fun i ia ic => ?_⟩
      by_cases ib : i = b
      · rw [ib]; exact h2
      · by_cases ib' : i = b'
        · rw [ib']; exact h3
        · exact h4 i ia ib ib' ic
  rw [bell]
  by_cases h : z a = z c ∧ z b = 0 ∧ z b' = 0 ∧ Rest a b b' c z
  · rw [if_pos (e.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (e.mp h')), if_neg h]

/-- **The swap circuit**: projecting `b`, `b'` onto the Bell pair takes the pairs `(a, b)`, `(b', c)` to the pair `(a, c)`. -/
theorem run_swap :
    run [swapGate b b'] ((swapPairs (swap_inj hab hab' hac hbb' hbc hb'c)).bells : Cube n → K) = bell a c := by
  funext z
  simp only [run]
  change act (two b b' (fun r => ketZeroBra r) (fun r => ketZeroBra r))
    (swapPairs (swap_inj hab hab' hac hbb' hbc hb'c)).bells z = bell a c z
  rw [act_two_apply hbb', bell_ac hab hab' hac hbb' hbc hb'c]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, bells_upd hab hab' hac hbb' hbc hb'c, ketZeroBra,
    Matrix.of_apply]
  by_cases hR : Rest a b b' c z
  · rcases fin2_cases (z a) with h1 | h1 <;> rcases fin2_cases (z b) with h2 | h2 <;>
      rcases fin2_cases (z b') with h3 | h3 <;> rcases fin2_cases (z c) with h4 | h4 <;>
      simp [h1, h2, h3, h4]
  · simp [hR]

/-- **Swapping never raises a price** when `b` and `b'` sit at one site: the long pair costs at most the two short ones. -/
theorem price_swap {v : AbsoluteValue K ℝ} (P : FlexPrice S v) (σ : Fin n → S) (hs : σ b = σ b') :
    P.val (Layout.wire (σ a) (σ c) (Fin 2)) (wire (Fin 2) K) ≤
      P.val (Layout.wire (σ a) (σ b) (Fin 2)) (wire (Fin 2) K) +
        P.val (Layout.wire (σ b) (σ c) (Fin 2)) (wire (Fin 2) K) := by
  have hT := price_two_le P σ b b' (fun r => (ketZeroBra r : Matrix (Fin 2) (Fin 2) K)) (fun r => ketZeroBra r)
    (fun r i j => by simp only [ketZeroBra, Matrix.of_apply]; split_ifs <;> simp)
    (fun r i j => by simp only [ketZeroBra, Matrix.of_apply]; split_ifs <;> simp)
    ((swapPairs (swap_inj hab hab' hac hbb' hbc hb'c)).bells)
  have hrun := run_swap (K := K) hab hab' hac hbb' hbc hb'c
  simp only [run] at hrun
  change act (two b b' (fun r => ketZeroBra r) (fun r => ketZeroBra r)) _ = _ at hrun
  rw [hrun, price_bell P σ hac, Pairs.price_bells, ← hs, val_wire_self, add_zero, Fin.sum_univ_two] at hT
  simpa [swapPairs, hs] using hT

end Four

/-! ## 4. It is OpenAI's `wire_triangle` at one bit -/

/-- **OpenAI's `wire_triangle` at one bit, from the swap circuit**: for every price and any three sites, the wire `x–z` costs at most
`x–y` plus `y–z`. Four qubits at `x, y, y, z`, two Bell pairs, one swap at `y`. -/
theorem wire_triangle_of_swap {v : AbsoluteValue K ℝ} (P : FlexPrice S v) (x y z : S) :
    P.real (Layout.wire x z (Fin 2)) (wire (Fin 2) K) ≤
      P.real (Layout.wire x y (Fin 2)) (wire (Fin 2) K) + P.real (Layout.wire y z (Fin 2)) (wire (Fin 2) K) := by
  have h := price_swap (n := 4) (a := 0) (b := 1) (b' := 2) (c := 3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) P ![x, y, y, z] rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  rw [P.val_eq_real _ (wire_ne_zero (Fin 2)), P.val_eq_real _ (wire_ne_zero (Fin 2)),
    P.val_eq_real _ (wire_ne_zero (Fin 2)), ← WithBot.coe_add, WithBot.coe_le_coe] at h
  exact h

/-- **The same statement, from OpenAI's lemma**: `wire_triangle_of_swap` and `FlexPrice.wire_triangle` at one bit are one statement. -/
theorem wire_triangle_openai {v : AbsoluteValue K ℝ} (P : FlexPrice S v) (x y z : S) :
    P.real (Layout.wire x z (Fin 2)) (wire (Fin 2) K) ≤
      P.real (Layout.wire x y (Fin 2)) (wire (Fin 2) K) + P.real (Layout.wire y z (Fin 2)) (wire (Fin 2) K) :=
  FlexPrice.wire_triangle P x y z (Fin 2)

/-- **With a direct-sum law**: `W {x, z} ≤ W {x, y} + W {y, z}`, the width of a pair is a pseudometric's triangle, from the swap. -/
theorem width_triangle_of_swap {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} [DecidableEq S] (P : Price W v) (x y z : S) :
    W {x, z} ≤ W {x, y} + W {y, z} := by
  have h := wire_triangle_of_swap P.toFlexPrice x y z
  simp only [FlexPrice.real, Price.val_wire, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_ofNat,
    WithBot.unbotD_coe] at h
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith

end RH.CircuitPrice
