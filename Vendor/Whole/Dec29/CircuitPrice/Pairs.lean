import Vendor.Whole.Dec29.CircuitPrice.Gates

/-!
# Many Bell pairs: `m` pairs cost `m` wires, so a circuit that makes them needs that much length

Tom, 2026-12-29: "we have a lot of pairs that likely are done already but name them".

What was there, used by name: OpenAI's prices are additive over tensor products (`FlexPrice.val_tmul`, `val_tpi`), one shared bit
on two sites costs `W {a, b} · log 2` (`Price.val_wire`), `dist a b · log 2` for a cold price (`width_pair`), a pair `a–c` costs at
most `a–b` plus `b–c` (`wire_triangle`, a contraction at `b`), and two crossing pairs on a square cannot be traded for planar
wires (`Tropical.Square.pair_price`, `tx`, the block obstruction). This file joins them to qubit states and circuits.

* `Pairs n m`: `m` disjoint pairs of qubits. `Pairs.bells`: a Bell pair on each, `0` elsewhere.
* **`price_bells`**: its price is exactly the sum of the `m` one-bit wires, for every price (push and pull through `emb`, then
  `val_tpi`). **`price_bells_width`**: `Σ W {σ aᵢ, σ bᵢ} · log 2`.
* **`bells_need_cost`**: every circuit integral at `v` that makes the pairs from the vacuum costs at least that.
  **`bells_need_length`**: for every cold price, over any field, its two-qubit length is at least `log 2 · Σ dist(σ aᵢ, σ bᵢ)`.
* **`pairs_across`**: if every pair spans at least `d`, the length is at least `m · d · log 2`: the wire a circuit needs grows with
  the number of pairs, not only with the distance. **`exists_cold_bells`**: a cold price exists and charges the pairs exactly that.

**Triviality check.** `price_bells` has two sides computed separately: the push sums the wires' product over the preimages of a
state, the pull reads the product off the state. The content of `pairs_across` is the factor `m`: a light-cone argument (some
chain of gates must join `aᵢ` to `bᵢ`) gives one distance, not `m` of them.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CircuitPrice

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor RH.OpenAIERH.Tensor
open Finset

variable {S K : Type} [Field K] {n m : ℕ}

/-- `m` disjoint pairs of qubits: pair `i` is `(a i, b i)`, and the `2m` qubits are distinct. -/
structure Pairs (n m : ℕ) where
  a : Fin m → Fin n
  b : Fin m → Fin n
  inj : Function.Injective (Sum.elim a b)

namespace Pairs

variable (P : Pairs n m)

theorem a_inj {i j : Fin m} (h : P.a i = P.a j) : i = j :=
  Sum.inl_injective (P.inj (a₁ := Sum.inl i) (a₂ := Sum.inl j) h)

theorem b_inj {i j : Fin m} (h : P.b i = P.b j) : i = j :=
  Sum.inr_injective (P.inj (a₁ := Sum.inr i) (a₂ := Sum.inr j) h)

theorem a_ne_b (i j : Fin m) : P.a i ≠ P.b j := fun h => Sum.inl_ne_inr (P.inj (a₁ := Sum.inl i) (a₂ := Sum.inr j) h)

/-- A Bell pair on each pair, every other qubit `0`. -/
def bells (x : Cube n) : K :=
  if (∀ i, x (P.a i) = x (P.b i)) ∧ ∀ q, (∀ i, q ≠ P.a i ∧ q ≠ P.b i) → x q = 0 then 1 else 0

open Classical in
/-- Letters put on the pairs, `0` elsewhere. -/
def emb (r : Fin m → Fin 2 × Fin 2) : Cube n := fun q =>
  if h : ∃ i, P.a i = q then (r h.choose).1 else if h' : ∃ i, P.b i = q then (r h'.choose).2 else 0

theorem emb_a (r : Fin m → Fin 2 × Fin 2) (i : Fin m) : P.emb r (P.a i) = (r i).1 := by
  have h : ∃ j, P.a j = P.a i := ⟨i, rfl⟩
  simp only [emb, dif_pos h]
  rw [P.a_inj h.choose_spec]

theorem emb_b (r : Fin m → Fin 2 × Fin 2) (i : Fin m) : P.emb r (P.b i) = (r i).2 := by
  have h0 : ¬ ∃ j, P.a j = P.b i := fun ⟨j, hj⟩ => P.a_ne_b j i hj
  have h : ∃ j, P.b j = P.b i := ⟨i, rfl⟩
  simp only [emb, dif_neg h0, dif_pos h]
  rw [P.b_inj h.choose_spec]

theorem emb_other (r : Fin m → Fin 2 × Fin 2) {q : Fin n} (hq : ∀ i, q ≠ P.a i ∧ q ≠ P.b i) : P.emb r q = 0 := by
  have h0 : ¬ ∃ j, P.a j = q := fun ⟨j, hj⟩ => (hq j).1 hj.symm
  have h1 : ¬ ∃ j, P.b j = q := fun ⟨j, hj⟩ => (hq j).2 hj.symm
  simp only [emb, dif_neg h0, dif_neg h1]

/-- The layout of `m` wires, wire `i` from the site of `a i` to the site of `b i`. -/
abbrev layout (σ : Fin n → S) : Layout S (Fin m → Fin 2 × Fin 2) :=
  Layout.pi fun i => Layout.wire (σ (P.a i)) (σ (P.b i)) (Fin 2)

theorem emb_local (σ : Fin n → S) : (P.layout σ).Local (cubeLayout σ) P.emb := by
  intro s r r' h q hq
  by_cases ha : ∃ i, P.a i = q
  · obtain ⟨i, rfl⟩ := ha
    rw [P.emb_a, P.emb_a]
    exact (h i).1 hq
  · by_cases hb : ∃ i, P.b i = q
    · obtain ⟨i, rfl⟩ := hb
      rw [P.emb_b, P.emb_b]
      exact (h i).2 hq
    · have hq' : ∀ i, q ≠ P.a i ∧ q ≠ P.b i := fun i => ⟨fun e => ha ⟨i, e.symm⟩, fun e => hb ⟨i, e.symm⟩⟩
      rw [P.emb_other r hq', P.emb_other r' hq']

theorem bells_emb (r : Fin m → Fin 2 × Fin 2) :
    (P.bells (P.emb r) : K) = tpi (fun _ : Fin m => wire (Fin 2) K) r := by
  have ho : ∀ q, (∀ i, q ≠ P.a i ∧ q ≠ P.b i) → P.emb r q = 0 := fun q hq => P.emb_other r hq
  rw [tpi_apply]
  by_cases h : ∀ i, (r i).1 = (r i).2
  · rw [bells, if_pos ⟨fun i => by rw [P.emb_a, P.emb_b, h i], ho⟩]
    exact (Finset.prod_eq_one fun i _ => by simp [wire, h i]).symm
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [bells, if_neg (fun h' => hi (by rw [← P.emb_a r i, ← P.emb_b r i]; exact h'.1 i))]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [wire, hi])).symm

theorem bells_eq_sum (y : Cube n) :
    (P.bells y : K) =
      ∑ r : Fin m → Fin 2 × Fin 2, if P.emb r = y then tpi (fun _ : Fin m => wire (Fin 2) K) r else 0 := by
  rw [Fintype.sum_eq_single (fun i => (y (P.a i), y (P.b i)))]
  · by_cases hy : ∀ q, (∀ i, q ≠ P.a i ∧ q ≠ P.b i) → y q = 0
    · have he : P.emb (fun i => (y (P.a i), y (P.b i))) = y := by
        funext q
        by_cases ha : ∃ i, P.a i = q
        · obtain ⟨i, rfl⟩ := ha; exact P.emb_a _ i
        · by_cases hb : ∃ i, P.b i = q
          · obtain ⟨i, rfl⟩ := hb; exact P.emb_b _ i
          · have hq : ∀ i, q ≠ P.a i ∧ q ≠ P.b i := fun i => ⟨fun e => ha ⟨i, e.symm⟩, fun e => hb ⟨i, e.symm⟩⟩
            rw [P.emb_other _ hq, hy q hq]
      rw [if_pos he, ← he, P.bells_emb, he]
    · have he : P.emb (fun i => (y (P.a i), y (P.b i))) ≠ y := by
        intro he
        apply hy
        intro q hq
        rw [← he]
        exact P.emb_other _ hq
      rw [if_neg he, bells, if_neg (fun h' => hy h'.2)]
  · intro r hr
    rw [if_neg]
    intro he
    apply hr
    funext i
    rw [← he, P.emb_a, P.emb_b]

/-- **`m` Bell pairs cost exactly `m` one-bit wires**, for every price. -/
theorem price_bells {v : AbsoluteValue K ℝ} (Q : FlexPrice S v) (σ : Fin n → S) :
    Q.val (cubeLayout σ) P.bells = ∑ i, Q.val (Layout.wire (σ (P.a i)) (σ (P.b i)) (Fin 2)) (wire (Fin 2) K) := by
  rw [← Q.val_tpi]
  exact le_antisymm (Q.val_le_of_push (P.emb_local σ) P.bells_eq_sum)
    (Q.val_le_of_pull (P.emb_local σ) (fun r => (P.bells_emb r).symm))

theorem price_bells_width {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} [DecidableEq S] (Q : Price W v)
    (σ : Fin n → S) :
    Q.val (cubeLayout σ) P.bells = ((∑ i, W {σ (P.a i), σ (P.b i)} * Real.log 2 : ℝ) : WithBot ℝ) := by
  rw [P.price_bells Q.toFlexPrice σ, WithBot.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Price.val_wire, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_ofNat]

/-- **A circuit that makes `m` Bell pairs costs at least `m` wires.** -/
theorem bells_need_cost {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} [DecidableEq S] (Q : Price W v)
    (σ : Fin n → S) (C : List (Gate n K)) (hC : ∀ g ∈ C, g.Integral v) (h : run C (vacuum : Cube n → K) = P.bells) :
    ∑ i, W {σ (P.a i), σ (P.b i)} * Real.log 2 ≤ cost W σ C := by
  have hc := price_le_cost Q σ C hC 0
  change Q.val (cubeLayout σ) (run C vacuum) ≤ _ at hc
  rwa [h, P.price_bells_width Q σ, WithBot.coe_le_coe] at hc

/-- **On the plane**: for every cold price, over any field, a circuit that makes the pairs has two-qubit length at least
`log 2` times the sum of their distances. -/
theorem bells_need_length [DecidableEq Plane] (H : ColdPrice K) (σ : Fin n → Plane) (C : List (Gate n K))
    (h : run C (vacuum : Cube n → K) = P.bells) :
    Real.log 2 * ∑ i, dist (σ (P.a i)) (σ (P.b i)) ≤ length σ C := by
  have hc := P.bells_need_cost H.toPrice σ C (fun g _ => g.integral_trivAV) h
  rw [cost_width_eq_length] at hc
  simp only [width_pair'] at hc
  rw [Finset.mul_sum]
  calc ∑ i, Real.log 2 * dist (σ (P.a i)) (σ (P.b i)) = ∑ i, dist (σ (P.a i)) (σ (P.b i)) * Real.log 2 :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ length σ C := hc

/-- **`m` pairs across a distance `d` need `m` times the wire.** If every pair spans at least `d`, every circuit that makes them has
two-qubit length at least `m · d · log 2`. -/
theorem pairs_across [DecidableEq Plane] (H : ColdPrice K) (σ : Fin n → Plane) {d : ℝ}
    (hd : ∀ i, d ≤ dist (σ (P.a i)) (σ (P.b i))) (C : List (Gate n K)) (h : run C (vacuum : Cube n → K) = P.bells) :
    m * d * Real.log 2 ≤ length σ C := by
  have hl := P.bells_need_length H σ C h
  have hs : (m : ℝ) * d ≤ ∑ i, dist (σ (P.a i)) (σ (P.b i)) := by
    calc (m : ℝ) * d = ∑ _i : Fin m, d := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hd i
  have h2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  nlinarith

/-- **Not vacuous**: a cold price exists (`ColdPrice.exists_pf`) and charges the pairs exactly `log 2` times the sum of their
distances. -/
theorem exists_cold_bells [DecidableEq Plane] (σ : Fin n → Plane) :
    ∃ H : ColdPrice ℚ, H.val (cubeLayout σ) (P.bells : Cube n → ℚ) =
      ((Real.log 2 * ∑ i, dist (σ (P.a i)) (σ (P.b i)) : ℝ) : WithBot ℝ) := by
  obtain ⟨H, -⟩ := ColdPrice.exists_pf ℚ
  refine ⟨H, ?_⟩
  rw [P.price_bells_width H.toPrice σ, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [width_pair', mul_comm]

end Pairs

end RH.CircuitPrice
