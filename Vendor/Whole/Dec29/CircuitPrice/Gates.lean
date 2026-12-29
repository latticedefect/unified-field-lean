import Vendor.Whole.Dec12.OpenaiErh.CodeTensor
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

/-!
# The price of a qubit circuit

Tom, 2026-12-29: "did we have anything about circuits, in rh-lean or the ymgap?", "don't we have the circstuit in this math we
are using", "Yes, write it".

The proof of the Riemann hypothesis in the tree runs through OpenAI's prices of tensors placed at points (`FlexPrice`, `Price`,
`ColdPrice`; `RH.riemann_hypothesis` uses `Resonance.Pulse` through `hasDigitCircuits`). Here those prices are put on states of
`n` qubits, qubit `i` at the site `σ i` (the tree's `cubeLayout`, from `RH.OpenAIERH.Tensor`), and on circuits acting on them.

* **One-qubit gates are free.** `price_layer_le`: a layer of one-qubit gates whose entries are integral at the place `v` never raises
  a price. `code_eq_layer`: the code transform of `CodeTensor` is the Hadamard gate on every qubit, so `price_walsh_le` is a case.
* **A two-qubit gate costs one wire.** `price_two_le`: a gate `Σ_{r < m} A r ⊗ B r` with integral terms raises a price by at most the
  price of a wire with `m` letters between the sites of its two qubits. The gate factors through the wire (`relay_pure`,
  `act_two_eq`). With a direct-sum law the wire costs `W {σ j, σ k} · log m` (`price_two_le_width`), nothing at one site.
* **Circuits.** `price_run_le`: a circuit raises a price by at most the sum of its wires; `price_le_cost`: from a basis state its
  output costs at most that. `cold_run_le`: for every cold price (the type of the RH proof's functionals `H`, `J`), over any field
  and with no condition on the gates, the cost is `log m` times the distance between the qubits of each two-qubit gate.
* **The bound is exact.** `price_bell`: the Bell pair costs exactly a one-bit wire. `run_bell`: Hadamard and a controlled NOT make
  it from the vacuum, so `price_le_cost` is an equality there (`bell_attains`). `bell_needs_length`: every circuit that makes the
  Bell pair has length at least `log 2` times the distance between its qubits; `exists_cold_bell`: a cold price exists
  (`ColdPrice.exists_pf`) and charges the pair exactly that. `no_bell_from_layers`: one-qubit gates never make a Bell pair between
  two distinct points.

**Triviality check.** `price_layer_le` is `mono_kernel` once the kernel is shown pure. The content of `price_two_le` is the
factorisation of a two-site gate through one wire, and that one wire is the exact price is `bell_attains`, whose two sides are
computed separately (`price_bell` by push and pull through `emb`, `run_bell` by the gate formula `act_two_apply`).
`no_bell_from_layers` is the known fact that product states stay product; it checks that the price sees entanglement.

**Not here.** The RH proof's own circuit (`Resonance.Fork`: products of signals split by direction) is not a circuit of `2 × 2`
gates, and is not priced here. No statement at the real place: `FlexPrice` asks for a nonarchimedean or trivial absolute value.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CircuitPrice

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor RH.OpenAIERH.Tensor
open Finset

/-- A gate of a circuit on `n` qubits: a layer of one-qubit gates, or a two-qubit gate on qubits `j`, `k` written with `m`
terms. -/
inductive Gate (n : ℕ) (K : Type)
  | layer (g : Fin n → Matrix (Fin 2) (Fin 2) K)
  | two (j k : Fin n) (m : ℕ) (A B : Fin m → Matrix (Fin 2) (Fin 2) K)

variable {S K : Type} [Field K] {n : ℕ}

/-! ## 1. Kernels -/

/-- A kernel acting on a state of `n` qubits: `(act k T) y = Σ_x T x · k (x, y)`. -/
def act (k : Cube n × Cube n → K) (T : Cube n → K) : Cube n → K :=
  fun y => ∑ x, T x * k (x, y)

/-- The code transform is a kernel. -/
theorem walsh_eq_act (T : Cube n → K) : walsh K T = act (code K n) T := rfl

/-- The identity on qubit `i`. -/
def keep (i : Fin n) (p : Cube n × Cube n) : K := if p.1 i = p.2 i then 1 else 0

/-- A layer of one-qubit gates: gate `g i` on qubit `i`, row the output bit, column the input bit. -/
def layer (g : Fin n → Matrix (Fin 2) (Fin 2) K) (p : Cube n × Cube n) : K :=
  ∏ i, g i (p.2 i) (p.1 i)

/-- A two-qubit gate on qubits `j` and `k`, written as `Σ_{r < m} A r ⊗ B r` (its operator-Schmidt form), the identity on
the other qubits. -/
def two (j k : Fin n) {m : ℕ} (A B : Fin m → Matrix (Fin 2) (Fin 2) K) (p : Cube n × Cube n) : K :=
  (∑ r, A r (p.2 j) (p.1 j) * B r (p.2 k) (p.1 k)) * ∏ i ∈ univ.filter (fun i => i ≠ j ∧ i ≠ k), keep i p

/-- The unnormalised Hadamard gate. -/
def hadamard : Matrix (Fin 2) (Fin 2) K := !![1, 1; 1, -1]

theorem hadamard_apply (a b : Fin 2) : (hadamard : Matrix (Fin 2) (Fin 2) K) a b = (-1) ^ (a.val * b.val) := by
  fin_cases a <;> fin_cases b <;> simp [hadamard]

/-- **The code transform is the Hadamard gate on every qubit.** -/
theorem code_eq_layer : code K n = layer (fun _ => hadamard) := by
  funext p
  simp only [code, layer, hadamard_apply]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-! ## 2. Which factors live at one site -/

theorem rel_cube {σ : Fin n → S} {s : S} {x y : Cube n} :
    (cubeLayout σ).rel s x y ↔ ∀ i, s = σ i → x i = y i := Iff.rfl

/-- A function of the input and output bits of qubit `i` lives at the site of qubit `i`. -/
theorem at_bit (σ : Fin n → S) (i : Fin n) (φ : Fin 2 → Fin 2 → K) :
    ((cubeLayout σ).prod (cubeLayout σ)).At (σ i) (fun p => φ (p.1 i) (p.2 i)) := by
  intro p q h
  have h1 : p.1 i = q.1 i := h.1 i rfl
  have h2 : p.2 i = q.2 i := h.2 i rfl
  simp only [h1, h2]

/-- **A layer of one-qubit gates is a pure kernel**: one factor per qubit, each at its qubit's site. -/
theorem layer_pure (σ : Fin n → S) (g : Fin n → Matrix (Fin 2) (Fin 2) K) :
    ((cubeLayout σ).prod (cubeLayout σ)).Pure (layer g) :=
  Layout.pure_prod (s := univ) (T := fun i (p : Cube n × Cube n) => g i (p.2 i) (p.1 i))
    (fun i _ => (at_bit σ i (fun a b => g i b a)).pure)

/-! ## 3. One-qubit layers are free -/

/-- **A layer of one-qubit gates whose entries are integral at `v` never raises a price.** With every gate the Hadamard
this is `price_walsh_le` (`code_eq_layer`). -/
theorem price_layer_le {v : AbsoluteValue K ℝ} (P : FlexPrice S v) (σ : Fin n → S)
    (g : Fin n → Matrix (Fin 2) (Fin 2) K) (hg : ∀ i a b, v (g i a b) ≤ 1) (T : Cube n → K) :
    P.val (cubeLayout σ) (act (layer g) T) ≤ P.val (cubeLayout σ) T := by
  refine P.mono_kernel (layer_pure σ g) (fun p => ?_) (fun y => rfl)
  simp only [layer]
  rw [AbsoluteValue.map_prod]
  exact Finset.prod_le_one (fun i _ => v.nonneg _) (fun i _ => hg i _ _)

/-! ## 4. A two-qubit gate costs one wire -/

/-- The layout of the state, a copy of the input and a wire from the site of qubit `j` to the site of qubit `k`. -/
abbrev relayLayout (σ : Fin n → S) (j k : Fin n) (m : ℕ) :=
  (cubeLayout σ).prod ((cubeLayout σ).prod (Layout.wire (σ j) (σ k) (Fin m)))

/-- The kernel that does a two-qubit gate with one wire: the wire's letter `r₁` read at qubit `j` applies `A r₁`, its letter
`r₂` read at qubit `k` applies `B r₂`, every other qubit is kept. -/
def relay (j k : Fin n) {m : ℕ} (A B : Fin m → Matrix (Fin 2) (Fin 2) K)
    (q : Cube n × (Cube n × (Fin m × Fin m))) : K :=
  A q.2.2.1 (q.1 j) (q.2.1 j) * B q.2.2.2 (q.1 k) (q.2.1 k) *
    ∏ i ∈ univ.filter (fun i => i ≠ j ∧ i ≠ k), (if q.2.1 i = q.1 i then 1 else 0)

/-- **The relay is a pure kernel**: its factor for `A` lives at the site of `j`, for `B` at the site of `k`, and the
factor keeping qubit `i` at the site of `i`. -/
theorem relay_pure (σ : Fin n → S) (j k : Fin n) {m : ℕ} (A B : Fin m → Matrix (Fin 2) (Fin 2) K) :
    (relayLayout σ j k m).Pure (relay j k A B) := by
  have e1 : (relayLayout σ j k m).At (σ j)
      (fun q : Cube n × (Cube n × (Fin m × Fin m)) => A q.2.2.1 (q.1 j) (q.2.1 j)) := by
    intro q q' h
    have h1 : q.1 j = q'.1 j := h.1 j rfl
    have h2 : q.2.1 j = q'.2.1 j := h.2.1 j rfl
    have h3 : q.2.2.1 = q'.2.2.1 := h.2.2.1 rfl
    simp only [h1, h2, h3]
  have e2 : (relayLayout σ j k m).At (σ k)
      (fun q : Cube n × (Cube n × (Fin m × Fin m)) => B q.2.2.2 (q.1 k) (q.2.1 k)) := by
    intro q q' h
    have h1 : q.1 k = q'.1 k := h.1 k rfl
    have h2 : q.2.1 k = q'.2.1 k := h.2.1 k rfl
    have h3 : q.2.2.2 = q'.2.2.2 := h.2.2.2 rfl
    simp only [h1, h2, h3]
  have e3 : ∀ i, (relayLayout σ j k m).At (σ i)
      (fun q : Cube n × (Cube n × (Fin m × Fin m)) => if q.2.1 i = q.1 i then (1 : K) else 0) := by
    intro i q q' h
    have h1 : q.1 i = q'.1 i := h.1 i rfl
    have h2 : q.2.1 i = q'.2.1 i := h.2.1 i rfl
    simp only [h1, h2]
  exact (e1.pure.mul e2.pure).mul (Layout.pure_prod fun i _ => (e3 i).pure)

theorem relay_le_one {v : AbsoluteValue K ℝ} (j k : Fin n) {m : ℕ} (A B : Fin m → Matrix (Fin 2) (Fin 2) K)
    (hA : ∀ r a b, v (A r a b) ≤ 1) (hB : ∀ r a b, v (B r a b) ≤ 1) (q : Cube n × (Cube n × (Fin m × Fin m))) :
    v (relay j k A B q) ≤ 1 := by
  simp only [relay, map_mul, AbsoluteValue.map_prod]
  refine mul_le_one₀ (mul_le_one₀ (hA _ _ _) (v.nonneg _) (hB _ _ _))
    (Finset.prod_nonneg fun _ _ => v.nonneg _) (Finset.prod_le_one (fun _ _ => v.nonneg _) fun i _ => ?_)
  split_ifs <;> simp

/-- The two-qubit gate is the relay contracted against the state and the wire. -/
theorem act_two_eq (j k : Fin n) {m : ℕ} (A B : Fin m → Matrix (Fin 2) (Fin 2) K) (T : Cube n → K) (y : Cube n) :
    act (two j k A B) T y =
      ∑ z : Cube n × (Fin m × Fin m), tmul T (wire (Fin m) K) z * relay j k A B (y, z) := by
  simp only [act, two, keep]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_eq_single r (fun r₂ h => by simp [tmul_apply, wire, Ne.symm h])]
  simp [tmul_apply, wire, relay]

/-- **A two-qubit gate whose terms are integral at `v` raises a price by at most the price of a wire with `m` letters
between the sites of its two qubits.** -/
theorem price_two_le {v : AbsoluteValue K ℝ} (P : FlexPrice S v) (σ : Fin n → S) (j k : Fin n) {m : ℕ}
    (A B : Fin m → Matrix (Fin 2) (Fin 2) K) (hA : ∀ r a b, v (A r a b) ≤ 1) (hB : ∀ r a b, v (B r a b) ≤ 1)
    (T : Cube n → K) :
    P.val (cubeLayout σ) (act (two j k A B) T) ≤
      P.val (cubeLayout σ) T + P.val (Layout.wire (σ j) (σ k) (Fin m)) (wire (Fin m) K) := by
  rw [← P.val_tmul]
  exact P.val_le_of_pull_contract ((cubeLayout σ).prod (Layout.wire (σ j) (σ k) (Fin m)))
    Prod.snd (relay j k A B) (Layout.local_snd _ _) (relay_pure σ j k A B) (relay_le_one j k A B hA hB)
    (act_two_eq j k A B T)

/-- **The same with a direct-sum law**: the wire costs `W {σ j, σ k} · log m`. When the two qubits sit at one site the
gate is free (`W {a} = 0`). -/
theorem price_two_le_width {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} [DecidableEq S] (P : Price W v)
    (σ : Fin n → S) (j k : Fin n) {m : ℕ} [NeZero m] (A B : Fin m → Matrix (Fin 2) (Fin 2) K)
    (hA : ∀ r a b, v (A r a b) ≤ 1) (hB : ∀ r a b, v (B r a b) ≤ 1) (T : Cube n → K) :
    P.val (cubeLayout σ) (act (two j k A B) T) ≤
      P.val (cubeLayout σ) T + ((W {σ j, σ k} * Real.log m : ℝ) : WithBot ℝ) := by
  have h := price_two_le P.toFlexPrice σ j k A B hA hB T
  rwa [Price.val_wire, Nat.card_eq_fintype_card, Fintype.card_fin] at h

/-! ## 5. Circuits -/

namespace Gate

/-- The kernel of a gate. -/
def kernel : Gate n K → Cube n × Cube n → K
  | .layer g => CircuitPrice.layer g
  | .two j k _ A B => CircuitPrice.two j k A B

/-- A gate is integral at `v` when its entries are. At the trivial absolute value every gate is. -/
def Integral (v : AbsoluteValue K ℝ) : Gate n K → Prop
  | .layer g => ∀ i a b, v (g i a b) ≤ 1
  | .two _ _ _ A B => (∀ r a b, v (A r a b) ≤ 1) ∧ ∀ r a b, v (B r a b) ≤ 1

/-- The cost of a gate: nothing for a layer of one-qubit gates, a wire for a two-qubit gate. -/
def cost [DecidableEq S] (W : Finset S → ℝ) (σ : Fin n → S) : Gate n K → ℝ
  | .layer _ => 0
  | .two j k m _ _ => W {σ j, σ k} * Real.log m

end Gate

/-- Run a circuit, first gate first. -/
def run : List (Gate n K) → (Cube n → K) → Cube n → K
  | [], T => T
  | g :: C, T => run C (act g.kernel T)

/-- The cost of a circuit: the wires of its two-qubit gates. -/
def cost [DecidableEq S] (W : Finset S → ℝ) (σ : Fin n → S) (C : List (Gate n K)) : ℝ :=
  (C.map (Gate.cost W σ)).sum

theorem price_gate_le {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} [DecidableEq S] (P : Price W v) (σ : Fin n → S)
    (g : Gate n K) (hg : g.Integral v) (T : Cube n → K) :
    P.val (cubeLayout σ) (act g.kernel T) ≤ P.val (cubeLayout σ) T + ((g.cost W σ : ℝ) : WithBot ℝ) := by
  cases g with
  | layer g =>
    simp only [Gate.kernel, Gate.cost, WithBot.coe_zero, add_zero]
    exact price_layer_le P.toFlexPrice σ g hg T
  | two j k m A B =>
    simp only [Gate.Integral] at hg
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : act (two j k A B) T = 0 := by
        funext y
        simp [act, two]
      simp only [Gate.kernel]
      rw [h0, P.val_zero]
      exact bot_le
    · have : NeZero m := ⟨hm.ne'⟩
      exact price_two_le_width P σ j k A B hg.1 hg.2 T

/-- **The price of a qubit circuit.** For every price with a direct-sum law and every place `v` at which the gates are
integral, running a circuit raises the price of a state by at most its cost: nothing for the one-qubit layers,
`W {σ j, σ k} · log m` for each two-qubit gate. -/
theorem price_run_le {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} [DecidableEq S] (P : Price W v) (σ : Fin n → S) :
    ∀ (C : List (Gate n K)), (∀ g ∈ C, g.Integral v) → ∀ T : Cube n → K,
      P.val (cubeLayout σ) (run C T) ≤ P.val (cubeLayout σ) T + ((cost W σ C : ℝ) : WithBot ℝ)
  | [], _, T => by simp [run, cost]
  | g :: C, hC, T => by
    have h1 := price_gate_le P σ g (hC g (List.mem_cons_self ..)) T
    have h2 := price_run_le P σ C (fun g' hg' => hC g' (List.mem_cons_of_mem _ hg')) (act g.kernel T)
    calc P.val (cubeLayout σ) (run (g :: C) T) = P.val (cubeLayout σ) (run C (act g.kernel T)) := rfl
      _ ≤ P.val (cubeLayout σ) (act g.kernel T) + ((cost W σ C : ℝ) : WithBot ℝ) := h2
      _ ≤ (P.val (cubeLayout σ) T + ((g.cost W σ : ℝ) : WithBot ℝ)) + ((cost W σ C : ℝ) : WithBot ℝ) := by
          gcongr
      _ = P.val (cubeLayout σ) T + ((cost W σ (g :: C) : ℝ) : WithBot ℝ) := by
          rw [add_assoc, ← WithBot.coe_add]
          simp [cost]

/-- **A circuit costs at least the price of what it makes from a basis state.** -/
theorem price_le_cost {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} [DecidableEq S] (P : Price W v) (σ : Fin n → S)
    (C : List (Gate n K)) (hC : ∀ g ∈ C, g.Integral v) (x₀ : Cube n) :
    P.val (cubeLayout σ) (run C (fun y => if y = x₀ then 1 else 0)) ≤ ((cost W σ C : ℝ) : WithBot ℝ) := by
  have h := price_run_le P σ C hC (fun y => if y = x₀ then 1 else 0)
  rwa [P.val_delta, zero_add] at h

/-! ## 6. On the plane: the functionals of the RH proof -/

/-- At the trivial absolute value every gate is integral. -/
theorem Gate.integral_trivAV (g : Gate n K) : g.Integral (trivAV K) := by
  cases g with
  | layer g => exact fun _ _ _ => trivAV_le_one _
  | two j k m A B => exact ⟨fun _ _ _ => trivAV_le_one _, fun _ _ _ => trivAV_le_one _⟩

/-- The length of a gate on the plane: `log m` times the distance between the qubits of a two-qubit gate. -/
def Gate.length (σ : Fin n → Plane) : Gate n K → ℝ
  | .layer _ => 0
  | .two j k m _ _ => dist (σ j) (σ k) * Real.log m

/-- The length of a circuit on the plane. -/
def length (σ : Fin n → Plane) (C : List (Gate n K)) : ℝ :=
  (C.map (Gate.length σ)).sum

theorem width_pair' [DecidableEq Plane] (a b : Plane) : Flat.width {a, b} = dist a b := by
  convert Flat.Cap.width_pair a b

theorem cost_width_eq_length [DecidableEq Plane] (σ : Fin n → Plane) (C : List (Gate n K)) :
    cost Flat.width σ C = length σ C := by
  unfold cost length
  congr 1
  refine List.map_congr_left fun g _ => ?_
  cases g with
  | layer g => rfl
  | two j k m A B => simp only [Gate.cost, Gate.length, width_pair']

/-- **A qubit circuit on the plane, priced by the functionals of the RH proof.** For every cold price `H` (OpenAI's
`ColdPrice`, the type of the two functionals `H`, `J` in `hasDigitCircuits`), over any field and with no condition on the
gates, running a circuit raises the price of a state by at most its length: `log m` times the distance between the two
qubits of each two-qubit gate. -/
theorem cold_run_le [DecidableEq Plane] (H : ColdPrice K) (σ : Fin n → Plane) (C : List (Gate n K))
    (T : Cube n → K) :
    H.val (cubeLayout σ) (run C T) ≤ H.val (cubeLayout σ) T + ((length σ C : ℝ) : WithBot ℝ) := by
  rw [← cost_width_eq_length]
  exact price_run_le H.toPrice σ C (fun g _ => g.integral_trivAV) T

/-! ## 7. The bound is attained: a Bell pair costs exactly one wire -/

/-- The Bell pair on qubits `j` and `k`, every other qubit `0`: `|00⟩ + |11⟩` on `j, k`. -/
def bell (j k : Fin n) (x : Cube n) : K :=
  if x j = x k ∧ ∀ i, i ≠ j → i ≠ k → x i = 0 then 1 else 0

/-- Two letters put at qubits `j` and `k`, `0` elsewhere. -/
def emb (j k : Fin n) (r : Fin 2 × Fin 2) : Cube n :=
  fun i => if i = j then r.1 else if i = k then r.2 else 0

theorem emb_local (σ : Fin n → S) (j k : Fin n) :
    (Layout.wire (σ j) (σ k) (Fin 2)).Local (cubeLayout σ) (emb j k) := by
  intro s r r' h i hi
  simp only [emb]
  split_ifs with h1 h2
  · subst h1; exact h.1 hi
  · subst h2; exact h.2 hi
  · rfl

theorem emb_left (j k : Fin n) (r : Fin 2 × Fin 2) : emb j k r j = r.1 := by simp [emb]

theorem emb_right {j k : Fin n} (hjk : j ≠ k) (r : Fin 2 × Fin 2) : emb j k r k = r.2 := by
  simp [emb, Ne.symm hjk]

theorem emb_other {j k i : Fin n} (hj : i ≠ j) (hk : i ≠ k) (r : Fin 2 × Fin 2) : emb j k r i = 0 := by
  simp [emb, hj, hk]

theorem bell_emb {j k : Fin n} (hjk : j ≠ k) (r : Fin 2 × Fin 2) : (bell j k (emb j k r) : K) = wire (Fin 2) K r := by
  have ho : ∀ i, i ≠ j → i ≠ k → emb j k r i = 0 := fun i hj hk => emb_other hj hk r
  by_cases h : r.1 = r.2
  · rw [bell, if_pos ⟨by rw [emb_left, emb_right hjk, h], ho⟩]
    simp [wire, h]
  · rw [bell, if_neg (fun h' => h (by rw [← emb_left j k r, ← emb_right hjk r]; exact h'.1))]
    simp [wire, h]

theorem bell_eq_sum {j k : Fin n} (hjk : j ≠ k) (y : Cube n) :
    (bell j k y : K) = ∑ r : Fin 2 × Fin 2, if emb j k r = y then wire (Fin 2) K r else 0 := by
  rw [Fintype.sum_eq_single (y j, y k)]
  · by_cases hy : ∀ i, i ≠ j → i ≠ k → y i = 0
    · have he : emb j k (y j, y k) = y := by
        funext i
        by_cases hj : i = j
        · subst hj; exact emb_left _ _ _
        · by_cases hk : i = k
          · subst hk; exact emb_right hjk _
          · rw [emb_other hj hk, hy i hj hk]
      rw [if_pos he, bell]
      by_cases h : y j = y k
      · rw [if_pos ⟨h, hy⟩]; simp [wire, h]
      · rw [if_neg (fun h' => h h'.1)]; simp [wire, h]
    · have he : emb j k (y j, y k) ≠ y := by
        intro he
        apply hy
        intro i hj hk
        rw [← he]
        exact emb_other hj hk _
      rw [if_neg he, bell, if_neg (fun h' => hy h'.2)]
  · intro r hr
    rw [if_neg]
    intro he
    apply hr
    rw [← he, emb_left, emb_right hjk]

/-- **The price of a Bell pair is the price of a one-bit wire between its two sites**, for every price. -/
theorem price_bell {v : AbsoluteValue K ℝ} (P : FlexPrice S v) (σ : Fin n → S) {j k : Fin n} (hjk : j ≠ k) :
    P.val (cubeLayout σ) (bell j k) = P.val (Layout.wire (σ j) (σ k) (Fin 2)) (wire (Fin 2) K) :=
  le_antisymm (P.val_le_of_push (emb_local σ j k) (bell_eq_sum hjk))
    (P.val_le_of_pull (emb_local σ j k) (fun r => (bell_emb hjk r).symm))

theorem price_bell_width {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} [DecidableEq S] (P : Price W v)
    (σ : Fin n → S) {j k : Fin n} (hjk : j ≠ k) :
    P.val (cubeLayout σ) (bell j k) = ((W {σ j, σ k} * Real.log 2 : ℝ) : WithBot ℝ) := by
  rw [price_bell P.toFlexPrice σ hjk, Price.val_wire, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_ofNat]

/-! ## 8. The Hadamard gate and a controlled NOT make the Bell pair -/

/-- The projections and the bit flip. -/
def proj0 : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, 0]
def proj1 : Matrix (Fin 2) (Fin 2) K := !![0, 0; 0, 1]
def pauliX : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 0]

/-- The controlled NOT, control `j`, target `k`: `P₀ ⊗ 1 + P₁ ⊗ X`, two terms. -/
def cnot (j k : Fin n) : Gate n K := .two j k 2 ![proj0, proj1] ![1, pauliX]

/-- The Hadamard gate on qubit `j`. -/
def hadamardOn (j : Fin n) : Gate n K := .layer fun i => if i = j then hadamard else 1

/-- The basis state with every qubit `0`. -/
def vacuum : Cube n → K := fun y => if y = 0 then 1 else 0

/-- `|0⟩ + |1⟩` on qubit `j`, `|0⟩` elsewhere. -/
def plus (j : Fin n) (y : Cube n) : K := if ∀ i, i ≠ j → y i = 0 then 1 else 0

theorem fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

theorem act_hadamardOn (j : Fin n) : act (hadamardOn j).kernel (vacuum : Cube n → K) = plus j := by
  funext y
  simp only [act, vacuum, Gate.kernel, hadamardOn]
  rw [Fintype.sum_eq_single 0 (fun x hx => by simp [hx])]
  simp only [if_true, one_mul, layer, Pi.zero_apply]
  have hf : ∀ i, (if i = j then (hadamard : Matrix (Fin 2) (Fin 2) K) else 1) (y i) 0 =
      if (i ≠ j → y i = 0) then 1 else 0 := by
    intro i
    by_cases hi : i = j
    · simp [hi, hadamard_apply]
    · by_cases hy : y i = 0 <;> simp [hi, hy, Matrix.one_apply]
  simp only [hf]
  rw [Finset.prod_boole, plus]
  by_cases h : ∀ i, i ≠ j → y i = 0
  · rw [if_pos (fun i _ => h i), if_pos h]
  · rw [if_neg (fun h' => h fun i => h' i (Finset.mem_univ i)), if_neg h]

/-- Qubits `j` and `k` of `z` set to `a` and `b`. -/
def upd (z : Cube n) (j k : Fin n) (a b : Fin 2) : Cube n := Function.update (Function.update z j a) k b

theorem upd_left {j k : Fin n} (hjk : j ≠ k) (z : Cube n) (a b : Fin 2) : upd z j k a b j = a := by
  simp [upd, Function.update_of_ne hjk]

theorem upd_right (z : Cube n) (j k : Fin n) (a b : Fin 2) : upd z j k a b k = b := by simp [upd]

theorem upd_other {j k i : Fin n} (hj : i ≠ j) (hk : i ≠ k) (z : Cube n) (a b : Fin 2) : upd z j k a b i = z i := by
  simp [upd, Function.update_of_ne hj, Function.update_of_ne hk]

/-- **A two-qubit gate reads only its two qubits**: the sum over the input runs over the four values at `j`, `k`. -/
theorem act_two_apply {j k : Fin n} (hjk : j ≠ k) {m : ℕ} (A B : Fin m → Matrix (Fin 2) (Fin 2) K)
    (T : Cube n → K) (z : Cube n) :
    act (two j k A B) T z =
      ∑ ab : Fin 2 × Fin 2, T (upd z j k ab.1 ab.2) * ∑ r, A r (z j) ab.1 * B r (z k) ab.2 := by
  symm
  refine Fintype.sum_of_injective (fun ab => upd z j k ab.1 ab.2) ?_ _ _ ?_ ?_
  · intro ab ab' h
    have h1 := congrFun h j
    have h2 := congrFun h k
    simp only [upd_left hjk, upd_right] at h1 h2
    exact Prod.ext h1 h2
  · intro y hy
    have : ∃ i, i ≠ j ∧ i ≠ k ∧ y i ≠ z i := by
      by_contra hcon
      push Not at hcon
      apply hy
      refine ⟨(y j, y k), funext fun i => ?_⟩
      show upd z j k (y j) (y k) i = y i
      by_cases hk : i = k
      · subst hk; exact upd_right _ _ _ _ _
      · by_cases hj : i = j
        · subst hj; exact upd_left hjk _ _ _
        · rw [upd_other hj hk, hcon i hj hk]
    obtain ⟨i, hj, hk, hne⟩ := this
    simp only [two, keep]
    rw [Finset.prod_eq_zero (i := i) (by simp [hj, hk]) (by simp [hne]), mul_zero, mul_zero]
  · intro ab
    simp only [two, keep, upd_left hjk, upd_right]
    rw [Finset.prod_eq_one (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [upd_other hi.1 hi.2])]
    rw [mul_one]

theorem plus_upd {j k : Fin n} (hjk : j ≠ k) (z : Cube n) (a b : Fin 2) :
    (plus j (upd z j k a b) : K) = if b = 0 ∧ ∀ i, i ≠ j → i ≠ k → z i = 0 then 1 else 0 := by
  rw [plus]
  by_cases h : b = 0 ∧ ∀ i, i ≠ j → i ≠ k → z i = 0
  · rw [if_pos h, if_pos]
    intro i hj
    by_cases hk : i = k
    · subst hk; rw [upd_right]; exact h.1
    · rw [upd_other hj hk]; exact h.2 i hj hk
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    refine ⟨?_, fun i hj hk => ?_⟩
    · have := h' k (Ne.symm hjk)
      rwa [upd_right] at this
    · have := h' i hj
      rwa [upd_other hj hk] at this

/-- **The circuit**: the Hadamard gate on `j`, then the controlled NOT from `j` to `k`, makes the Bell pair from the vacuum. -/
theorem run_bell {j k : Fin n} (hjk : j ≠ k) :
    run [hadamardOn j, cnot j k] (vacuum : Cube n → K) = bell j k := by
  funext z
  simp only [run]
  rw [act_hadamardOn]
  change act (two j k ![proj0, proj1] ![1, pauliX]) (plus j) z = bell j k z
  rw [act_two_apply hjk]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, plus_upd hjk]
  by_cases hC : ∀ i, i ≠ j → i ≠ k → z i = 0
  · rcases fin2_cases (z j) with h1 | h1 <;> rcases fin2_cases (z k) with h2 | h2 <;>
      simp [h1, h2, bell, proj0, proj1, pauliX]
  · simp [hC, bell]

/-- **The bound is attained.** The circuit's cost is one wire, `W {σ j, σ k} · log 2`, and the price of what it makes from
the vacuum (price `0`) is exactly that: the inequality `price_le_cost` is an equality here, for every price. -/
theorem bell_attains {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} [DecidableEq S] (P : Price W v) (σ : Fin n → S)
    {j k : Fin n} (hjk : j ≠ k) :
    cost W σ [(hadamardOn j : Gate n K), cnot j k] = W {σ j, σ k} * Real.log 2 ∧
      P.val (cubeLayout σ) (run [hadamardOn j, cnot j k] (vacuum : Cube n → K)) =
        ((cost W σ [(hadamardOn j : Gate n K), cnot j k] : ℝ) : WithBot ℝ) := by
  have hc : cost W σ [(hadamardOn j : Gate n K), cnot j k] = W {σ j, σ k} * Real.log 2 := by
    simp [cost, Gate.cost, hadamardOn, cnot]
  refine ⟨hc, ?_⟩
  rw [run_bell hjk, price_bell_width P σ hjk, hc]

/-- **A Bell pair needs the length.** For every cold price, any circuit, over any field, that makes the Bell pair on
qubits `j` and `k` from the vacuum has length at least `log 2` times the distance between them. -/
theorem bell_needs_length [DecidableEq Plane] (H : ColdPrice K) (σ : Fin n → Plane) {j k : Fin n} (hjk : j ≠ k)
    (C : List (Gate n K)) (hC : run C (vacuum : Cube n → K) = bell j k) :
    dist (σ j) (σ k) * Real.log 2 ≤ length σ C := by
  have h := price_le_cost H.toPrice σ C (fun g _ => g.integral_trivAV) 0
  change H.val (cubeLayout σ) (run C vacuum) ≤ _ at h
  rw [hC, price_bell_width H.toPrice σ hjk, cost_width_eq_length, width_pair', WithBot.coe_le_coe] at h
  exact h

/-- **Not vacuous**: a cold price exists (OpenAI's `ColdPrice.exists_pf`), and in it the Bell pair on qubits at two points
costs exactly `log 2` times their distance. -/
theorem exists_cold_bell [DecidableEq Plane] (σ : Fin n → Plane) {j k : Fin n} (hjk : j ≠ k) :
    ∃ H : ColdPrice ℚ, H.val (cubeLayout σ) (bell j k) = ((dist (σ j) (σ k) * Real.log 2 : ℝ) : WithBot ℝ) := by
  obtain ⟨H, -⟩ := ColdPrice.exists_pf ℚ
  exact ⟨H, by rw [price_bell_width H.toPrice σ hjk, width_pair']⟩

/-! ## 9. Check: the price sees entanglement -/

theorem length_layers (σ : Fin n → Plane) (C : List (Gate n K)) (hC : ∀ g ∈ C, ∃ l, g = .layer l) :
    length σ C = 0 := by
  unfold length
  rw [List.sum_eq_zero]
  intro x hx
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  obtain ⟨l, rfl⟩ := hC g hg
  rfl

/-- **One-qubit gates never make a Bell pair between two distinct points.** Over `ℚ`, from the cold price of
`ColdPrice.exists_pf`: such a circuit has length `0`, a Bell pair needs `log 2` times the distance. -/
theorem no_bell_from_layers [DecidableEq Plane] (σ : Fin n → Plane) {j k : Fin n} (hjk : j ≠ k) (hσ : σ j ≠ σ k)
    (C : List (Gate n ℚ)) (hC : ∀ g ∈ C, ∃ l, g = .layer l) :
    run C (vacuum : Cube n → ℚ) ≠ bell j k := by
  intro h
  obtain ⟨H, -⟩ := ColdPrice.exists_pf ℚ
  have := bell_needs_length H σ hjk C h
  rw [length_layers σ C hC] at this
  have hd : 0 < dist (σ j) (σ k) := dist_pos.mpr hσ
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith [mul_pos hd hl]

end RH.CircuitPrice
