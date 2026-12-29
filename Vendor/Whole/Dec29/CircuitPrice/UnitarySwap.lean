import Vendor.Whole.Dec29.CircuitPrice.Swap

/-!
# The unitary swap: all four Bell outcomes, corrected by one two-bit wire from the swap site to `c`

Tom, 2026-12-29: "Unitary swap", "Price all four Bell outcomes with Pauli corrections: one wire from the swap site to c".

`Swap.lean`'s gate keeps one outcome of a Bell measurement. Here the measurement is replaced by its coherent form: at the swap site the
Bell basis is rotated to the computational one (`cnot b b'`, then the Hadamard gate on `b`), and the outcome `(u, m)` left on `b, b'`
corrects `c` with `X^m` and `Z^u` (`cnot b' c`, then `cz b c`).

* **`run_unitary_swap`**: the circuit takes the two Bell pairs `(a, b)`, `(b', c)` to the long pair `(a, c)` with `b` and `b'` left in
  `|+⟩|+⟩`, on all four outcomes at once, every coefficient `1` (`step_cnot`, `step_hadamard`, `step_correct_x`, `step_correct_z`).
* **`unitary_swap_cost`**: its cost is `W {σ b, σ b'} log 2 + W {σ b', σ c} log 2 + W {σ b, σ c} log 2`;
  **`unitary_swap_cost_site`**: with `b`, `b'` at one site `s`, it is `W {s, σ c} · log 4`: one wire of four letters, two bits, from the
  swap site to `c`, and nothing inside the site.
* **`price_long_pair`**: the output costs exactly the long pair's wire; `b` and `b'` in `|+⟩` add nothing.
* **`price_unitary_swap`**: so `val(a–c) ≤ val(a–b) + val(b–c) + W {s, σ c} log 4`.

**What the price does and does not see.** The projected swap (`swapGate`) makes the same long pair at no cost and keeps one outcome in four;
the unitary one keeps all four and pays the two bits to `c`. The output's price is the same in both, the long pair's, and the triangle
inequality (`price_swap`) already bounds it with nothing paid. So the price charges the correction but does not force it. That a unitary
circuit must send the two bits is a statement about the reduced state of `a` and `c`, not about these prices, and it is not proved here.

**Triviality check.** The content is the four computations: each gate is evaluated through `act_two_apply` or `act_hadamardOn_apply` on the
sixteen values of `a, b, b', c`, and the signs `(-1)^{(z a)(z b)}` that the Hadamard gate leaves are removed exactly by `Z^u`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CircuitPrice

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor RH.OpenAIERH.Tensor
open Finset

variable {S K : Type} [Field K] {n : ℕ}

/-! ## 1. The gates -/

def pauliZ : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, -1]

/-- The controlled `Z` from `j` to `k`: `P₀ ⊗ 1 + P₁ ⊗ Z`. -/
def cz (j k : Fin n) : Gate n K := .two j k 2 ![proj0, proj1] ![1, pauliZ]

/-- **The unitary swap**: rotate `b, b'` to the computational basis, then correct `c` by `X^{b'}` and `Z^{b}`. -/
def unitarySwap (b b' c : Fin n) : List (Gate n K) := [cnot b b', hadamardOn b, cnot b' c, cz b c]

/-- **A one-qubit Hadamard gate reads only its qubit.** -/
theorem act_hadamardOn_apply (j : Fin n) (T : Cube n → K) (z : Cube n) :
    act (hadamardOn j).kernel T z = ∑ u, T (Function.update z j u) * hadamard (z j) u := by
  simp only [act, Gate.kernel, hadamardOn, layer]
  symm
  refine Fintype.sum_of_injective (fun u => Function.update z j u) (Function.update_injective z j) _ _ ?_ ?_
  · intro y hy
    obtain ⟨i, hi, hne⟩ : ∃ i, i ≠ j ∧ y i ≠ z i := by
      by_contra hcon
      push Not at hcon
      refine hy ⟨y j, funext fun i => ?_⟩
      by_cases h : i = j
      · subst h; simp
      · simp [Function.update_of_ne h, hcon i h]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, Ne.symm hne]), mul_zero]
  · intro u
    rw [Fintype.prod_eq_single j (fun i hi => by simp [hi, Matrix.one_apply])]
    simp

/-! ## 2. The four steps -/

section Steps

variable {a b b' c : Fin n}

/-- After the controlled NOT at the swap site. -/
def psi1 (a b b' c : Fin n) (z : Cube n) : K :=
  if z a = z b ∧ z b' = z b + z c ∧ Rest a b b' c z then 1 else 0

/-- After the Hadamard gate on `b`. -/
def psi2 (a b b' c : Fin n) (z : Cube n) : K :=
  if z b' = z a + z c ∧ Rest a b b' c z then (-1) ^ ((z a).val * (z b).val) else 0

/-- After the correction `X^{b'}` on `c`. -/
def psi3 (a b b' c : Fin n) (z : Cube n) : K :=
  if z a = z c ∧ Rest a b b' c z then (-1) ^ ((z a).val * (z b).val) else 0

/-- The long pair `(a, c)`, `b` and `b'` free (`|+⟩|+⟩`), every other qubit `0`. -/
def longPair (a b b' c : Fin n) (z : Cube n) : K :=
  if z a = z c ∧ Rest a b b' c z then 1 else 0

variable (hab : a ≠ b) (hab' : a ≠ b') (hac : a ≠ c) (hbb' : b ≠ b') (hbc : b ≠ c) (hb'c : b' ≠ c)
include hab hab' hac hbb' hbc hb'c

theorem rest_update_iff {q : Fin n} (hq : q = b ∨ q = b' ∨ q = c) (z : Cube n) (u : Fin 2) :
    Rest a b b' c (Function.update z q u) ↔ Rest a b b' c z := by
  have hne : ∀ r, r ≠ b → r ≠ b' → r ≠ c → r ≠ q := by
    intro r rb rb' rc
    rcases hq with rfl | rfl | rfl <;> assumption
  constructor
  · intro h r ra rb rb' rc
    have := h r ra rb rb' rc
    rwa [Function.update_of_ne (hne r rb rb' rc)] at this
  · intro h r ra rb rb' rc
    rw [Function.update_of_ne (hne r rb rb' rc)]
    exact h r ra rb rb' rc

theorem rest_upd_iff {j k : Fin n} (hj : j = b ∨ j = b' ∨ j = c) (hk : k = b ∨ k = b' ∨ k = c) (z : Cube n)
    (u w : Fin 2) : Rest a b b' c (upd z j k u w) ↔ Rest a b b' c z := by
  unfold upd
  rw [rest_update_iff hab hab' hac hbb' hbc hb'c hk, rest_update_iff hab hab' hac hbb' hbc hb'c hj]

theorem psi1_update (z : Cube n) (u : Fin 2) :
    (psi1 a b b' c (Function.update z b u) : K) = if z a = u ∧ z b' = u + z c ∧ Rest a b b' c z then 1 else 0 := by
  have ya : Function.update z b u a = z a := Function.update_of_ne hab u z
  have yb : Function.update z b u b = u := Function.update_self b u z
  have yb' : Function.update z b u b' = z b' := Function.update_of_ne (Ne.symm hbb') u z
  have yc : Function.update z b u c = z c := Function.update_of_ne (Ne.symm hbc) u z
  have hR := rest_update_iff hab hab' hac hbb' hbc hb'c (q := b) (Or.inl rfl) z u
  rw [psi1, ya, yb, yb', yc]
  by_cases h : z a = u ∧ z b' = u + z c ∧ Rest a b b' c z
  · rw [if_pos ⟨h.1, h.2.1, hR.mpr h.2.2⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨h'.1, h'.2.1, hR.mp h'.2.2⟩), if_neg h]

theorem psi2_upd (z : Cube n) (u w : Fin 2) :
    (psi2 a b b' c (upd z b' c u w) : K) =
      if u = z a + w ∧ Rest a b b' c z then (-1) ^ ((z a).val * (z b).val) else 0 := by
  have ya : upd z b' c u w a = z a := upd_other hab' hac z u w
  have yb : upd z b' c u w b = z b := upd_other hbb' hbc z u w
  have yb' : upd z b' c u w b' = u := upd_left hb'c z u w
  have yc : upd z b' c u w c = w := upd_right z b' c u w
  have hR := rest_upd_iff hab hab' hac hbb' hbc hb'c (j := b') (k := c) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) z u w
  rw [psi2, ya, yb, yb', yc]
  by_cases h : u = z a + w ∧ Rest a b b' c z
  · rw [if_pos ⟨h.1, hR.mpr h.2⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨h'.1, hR.mp h'.2⟩), if_neg h]

theorem psi3_upd (z : Cube n) (u w : Fin 2) :
    (psi3 a b b' c (upd z b c u w) : K) = if z a = w ∧ Rest a b b' c z then (-1) ^ ((z a).val * u.val) else 0 := by
  have ya : upd z b c u w a = z a := upd_other hab hac z u w
  have yb : upd z b c u w b = u := upd_left hbc z u w
  have yc : upd z b c u w c = w := upd_right z b c u w
  have hR := rest_upd_iff hab hab' hac hbb' hbc hb'c (j := b) (k := c) (Or.inl rfl) (Or.inr (Or.inr rfl)) z u w
  rw [psi3, ya, yb, yc]
  by_cases h : z a = w ∧ Rest a b b' c z
  · rw [if_pos ⟨h.1, hR.mpr h.2⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨h'.1, hR.mp h'.2⟩), if_neg h]

/-- **Step 1**: the controlled NOT from `b` to `b'`. -/
theorem step_cnot :
    act (cnot b b' : Gate n K).kernel (swapPairs (swap_inj hab hab' hac hbb' hbc hb'c)).bells = psi1 a b b' c := by
  funext z
  change act (two b b' ![proj0, proj1] ![1, pauliX]) _ z = _
  rw [act_two_apply hbb']
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, bells_upd hab hab' hac hbb' hbc hb'c, psi1]
  by_cases hR : Rest a b b' c z
  · rcases fin2_cases (z a) with h1 | h1 <;> rcases fin2_cases (z b) with h2 | h2 <;>
      rcases fin2_cases (z b') with h3 | h3 <;> rcases fin2_cases (z c) with h4 | h4 <;>
      simp [hR, h1, h2, h3, h4, proj0, proj1, pauliX]
  · simp [hR]

/-- **Step 2**: the Hadamard gate on `b`. -/
theorem step_hadamard : act (hadamardOn b : Gate n K).kernel (psi1 a b b' c) = psi2 a b b' c := by
  funext z
  rw [act_hadamardOn_apply]
  simp only [Fin.sum_univ_two, psi1_update hab hab' hac hbb' hbc hb'c, psi2, hadamard_apply]
  by_cases hR : Rest a b b' c z
  · rcases fin2_cases (z a) with h1 | h1 <;> rcases fin2_cases (z b) with h2 | h2 <;>
      rcases fin2_cases (z b') with h3 | h3 <;> rcases fin2_cases (z c) with h4 | h4 <;>
      simp [hR, h1, h2, h3, h4]
  · simp [hR]

/-- **Step 3**: the correction `X^{b'}` on `c`. -/
theorem step_correct_x : act (cnot b' c : Gate n K).kernel (psi2 a b b' c) = psi3 a b b' c := by
  funext z
  change act (two b' c ![proj0, proj1] ![1, pauliX]) _ z = _
  rw [act_two_apply hb'c]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, psi2_upd hab hab' hac hbb' hbc hb'c, psi3]
  by_cases hR : Rest a b b' c z
  · rcases fin2_cases (z a) with h1 | h1 <;> rcases fin2_cases (z b) with h2 | h2 <;>
      rcases fin2_cases (z b') with h3 | h3 <;> rcases fin2_cases (z c) with h4 | h4 <;>
      simp [hR, h1, h2, h3, h4, proj0, proj1, pauliX]
  · simp [hR]

/-- **Step 4**: the correction `Z^{b}` on `c`, which removes the Hadamard gate's signs. -/
theorem step_correct_z : act (cz b c : Gate n K).kernel (psi3 a b b' c) = longPair a b b' c := by
  funext z
  change act (two b c ![proj0, proj1] ![1, pauliZ]) _ z = _
  rw [act_two_apply hbc]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, psi3_upd hab hab' hac hbb' hbc hb'c, longPair]
  by_cases hR : Rest a b b' c z
  · rcases fin2_cases (z a) with h1 | h1 <;> rcases fin2_cases (z b) with h2 | h2 <;>
      rcases fin2_cases (z c) with h4 | h4 <;>
      simp [hR, h1, h2, h4, proj0, proj1, pauliZ]
  · simp [hR]

/-- **The unitary swap takes the pairs `(a, b)`, `(b', c)` to the long pair `(a, c)`, on all four outcomes.** -/
theorem run_unitary_swap :
    run (unitarySwap b b' c) ((swapPairs (swap_inj hab hab' hac hbb' hbc hb'c)).bells : Cube n → K) =
      longPair a b b' c := by
  simp only [unitarySwap, run]
  rw [step_cnot hab hab' hac hbb' hbc hb'c, step_hadamard hab hab' hac hbb' hbc hb'c,
    step_correct_x hab hab' hac hbb' hbc hb'c, step_correct_z hab hab' hac hbb' hbc hb'c]

end Steps

/-! ## 3. Its cost, and the price of what it makes -/

/-- The cost of the unitary swap: the controlled NOT inside the swap site, and the two corrections to `c`. -/
theorem unitary_swap_cost [DecidableEq S] (W : Finset S → ℝ) (σ : Fin n → S) (b b' c : Fin n) :
    cost W σ (unitarySwap b b' c : List (Gate n K)) =
      W {σ b, σ b'} * Real.log 2 + W {σ b', σ c} * Real.log 2 + W {σ b, σ c} * Real.log 2 := by
  simp [cost, unitarySwap, Gate.cost, cnot, hadamardOn, cz]
  ring

/-- **With `b` and `b'` at one site, the unitary swap costs one wire of four letters from that site to `c`**, `W {s, σ c} · log 4`. -/
theorem unitary_swap_cost_site {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} [DecidableEq S] (P : Price W v)
    (σ : Fin n → S) {b b' c : Fin n} (hs : σ b = σ b') :
    cost W σ (unitarySwap b b' c : List (Gate n K)) = W {σ b, σ c} * Real.log 4 := by
  rw [unitary_swap_cost, ← hs, Finset.pair_eq_singleton, P.width_singleton,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

theorem unitarySwap_integral {v : AbsoluteValue K ℝ} (b b' c : Fin n) :
    ∀ g ∈ (unitarySwap b b' c : List (Gate n K)), g.Integral v := by
  intro g hg
  simp only [unitarySwap, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · refine ⟨fun r i j => ?_, fun r i j => ?_⟩ <;>
      fin_cases r <;> fin_cases i <;> fin_cases j <;> simp [proj0, proj1, pauliX]
  · intro i x y
    by_cases hi : i = b
    · simp [hi, hadamard_apply]
    · simp only [hi, if_false, Matrix.one_apply]
      split_ifs <;> simp
  · refine ⟨fun r i j => ?_, fun r i j => ?_⟩ <;>
      fin_cases r <;> fin_cases i <;> fin_cases j <;> simp [proj0, proj1, pauliX]
  · refine ⟨fun r i j => ?_, fun r i j => ?_⟩ <;>
      fin_cases r <;> fin_cases i <;> fin_cases j <;> simp [proj0, proj1, pauliZ]

section Output

variable {a b b' c : Fin n}

/-- The long pair's letters at `a`, `c` and the two free letters at `b`, `b'`, `0` elsewhere. -/
def embL (a b b' c : Fin n) (p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : Cube n :=
  fun q => if q = a then p.1.1 else if q = c then p.1.2 else if q = b then p.2.1 else if q = b' then p.2.2 else 0

/-- A wire from `a` to `c`, and one letter at each of `b`, `b'`. -/
abbrev longLayout (σ : Fin n → S) (a b b' c : Fin n) : Layout S ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :=
  (Layout.wire (σ a) (σ c) (Fin 2)).prod ((Layout.atom (σ b) (Fin 2)).prod (Layout.atom (σ b') (Fin 2)))

variable (hab : a ≠ b) (hab' : a ≠ b') (hac : a ≠ c) (hbb' : b ≠ b') (hbc : b ≠ c) (hb'c : b' ≠ c)
include hab hab' hac hbb' hbc hb'c

theorem embL_local (σ : Fin n → S) : (longLayout σ a b b' c).Local (cubeLayout σ) (embL a b b' c) := by
  intro s p p' h q hq
  simp only [embL]
  split_ifs with h1 h2 h3 h4
  · subst h1; exact h.1.1 hq
  · subst h2; exact h.1.2 hq
  · subst h3; exact h.2.1 hq
  · subst h4; exact h.2.2 hq
  · rfl

theorem embL_apply (p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    embL a b b' c p a = p.1.1 ∧ embL a b b' c p c = p.1.2 ∧ embL a b b' c p b = p.2.1 ∧
      embL a b b' c p b' = p.2.2 ∧ Rest a b b' c (embL a b b' c p) := by
  refine ⟨by simp [embL], by simp [embL, Ne.symm hac], by simp [embL, Ne.symm hab, hbc],
    by simp [embL, Ne.symm hab', hb'c, Ne.symm hbb'], fun q qa qb qb' qc => by simp [embL, qa, qb, qb', qc]⟩

theorem longPair_embL (p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    (longPair a b b' c (embL a b b' c p) : K) = tmul (wire (Fin 2) K) (fun _ => 1) p := by
  obtain ⟨e1, e2, -, -, e5⟩ := embL_apply hab hab' hac hbb' hbc hb'c p
  by_cases h : p.1.1 = p.1.2
  · rw [longPair, if_pos ⟨by rw [e1, e2, h], e5⟩]
    simp [tmul_apply, wire, h]
  · rw [longPair, if_neg (fun h' => h (by rw [← e1, ← e2]; exact h'.1))]
    simp [tmul_apply, wire, h]

theorem longPair_eq_sum (y : Cube n) :
    (longPair a b b' c y : K) =
      ∑ p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), if embL a b b' c p = y then tmul (wire (Fin 2) K) (fun _ => 1) p else 0 := by
  rw [Fintype.sum_eq_single ((y a, y c), (y b, y b'))]
  · by_cases hy : Rest a b b' c y
    · have he : embL a b b' c ((y a, y c), (y b, y b')) = y := by
        funext q
        simp only [embL]
        split_ifs with h1 h2 h3 h4
        · rw [h1]
        · rw [h2]
        · rw [h3]
        · rw [h4]
        · exact (hy q h1 h3 h4 h2).symm
      rw [if_pos he, ← longPair_embL hab hab' hac hbb' hbc hb'c, he]
    · have he : embL a b b' c ((y a, y c), (y b, y b')) ≠ y := by
        intro he
        apply hy
        rw [← he]
        exact (embL_apply hab hab' hac hbb' hbc hb'c _).2.2.2.2
      rw [if_neg he, longPair, if_neg (fun h' => hy h'.2)]
  · intro p hp
    rw [if_neg]
    intro he
    obtain ⟨e1, e2, e3, e4, -⟩ := embL_apply hab hab' hac hbb' hbc hb'c p
    apply hp
    rw [← he, e1, e2, e3, e4]

/-- **The output costs exactly the long pair's wire**, for every price: `b` and `b'` left in `|+⟩` add nothing. -/
theorem price_long_pair {v : AbsoluteValue K ℝ} (P : FlexPrice S v) (σ : Fin n → S) :
    P.val (cubeLayout σ) (longPair a b b' c) = P.val (Layout.wire (σ a) (σ c) (Fin 2)) (wire (Fin 2) K) := by
  have e : P.val (cubeLayout σ) (longPair a b b' c) =
      P.val (longLayout σ a b b' c) (tmul (wire (Fin 2) K) (fun _ => 1)) :=
    le_antisymm (P.val_le_of_push (embL_local hab hab' hac hbb' hbc hb'c σ) (longPair_eq_sum hab hab' hac hbb' hbc hb'c))
      (P.val_le_of_pull (embL_local hab hab' hac hbb' hbc hb'c σ) (fun p => (longPair_embL hab hab' hac hbb' hbc hb'c p).symm))
  rw [e, P.val_tmul, P.val_one, add_zero]

/-- **The unitary swap's price bound**: the long pair costs at most the two short ones plus one two-bit wire from the swap site to `c`.
Weaker than `price_swap`, which pays nothing: the price charges the correction, it does not force it. -/
theorem price_unitary_swap {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} [DecidableEq S] (P : Price W v) (σ : Fin n → S)
    (hs : σ b = σ b') :
    P.val (Layout.wire (σ a) (σ c) (Fin 2)) (wire (Fin 2) K) ≤
      P.val (Layout.wire (σ a) (σ b) (Fin 2)) (wire (Fin 2) K) + P.val (Layout.wire (σ b) (σ c) (Fin 2)) (wire (Fin 2) K) +
        ((W {σ b, σ c} * Real.log 4 : ℝ) : WithBot ℝ) := by
  have h := price_run_le P σ (unitarySwap b b' c) (unitarySwap_integral b b' c)
    ((swapPairs (swap_inj hab hab' hac hbb' hbc hb'c)).bells)
  rw [run_unitary_swap hab hab' hac hbb' hbc hb'c, price_long_pair hab hab' hac hbb' hbc hb'c P.toFlexPrice σ,
    Pairs.price_bells, unitary_swap_cost_site P σ hs, Fin.sum_univ_two] at h
  simpa [swapPairs, hs] using h

end Output

end RH.CircuitPrice
