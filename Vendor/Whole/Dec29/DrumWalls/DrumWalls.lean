import Vendor.Whole.Dec27.SeedShell.Seed

/-!
# Drums and walls: of the 144 pair patterns, 36 are pinned at the walls, and 7 of those are standing waves

**Status: speculative and exploratory** (Tom, 2026-12-29: "I don't know i don't think we know what the fuck we are doing here and all the alpah work should be marked speculative explortoryr"). The theorems below are proved mathematics; every reading of them as `α`, light, a share of the coupling or the electromagnetic force is a guess, not a result.

Tom, 2026-12-29: "or windows drums walls to transmit"; "Prove the 36".

**What the tree had**, used here by name: the twelve contacts of a cell of the close packing (`RH.TwelveRound.contacts`), the cube's 48 moves on them
(`Move`, `move`), the one-fold signs (`sgn`), the count `144 − 7 = 137` by the character formula (`ringing_seven`, `ringing_137`), a signed pattern never going back
or straight through (`signed_never_straight`), and the 144 pairs that Frobenius at 11 counts (`RH.SeedShell.norm_eleven_ncard`, `vertex_contact`).

**The two walls.** A ripple that comes in at the contact `c` and goes back out at `c` has bounced off the wall; one that goes out at `−c` has gone straight through.
A pair pattern `F` is *pinned* at a contact when `F (c, c) = 0` and `F (c, −c) = 0`.

**The ten kinds.** The patterns on the `12 × 12` pairs, `F : Ct × Ct → K` over any field of characteristic zero, split by the cube's moves into ten kinds, one for each
character `chi k` of the 48 moves: four one-fold (`k = 0, 1, 2, 3`: no sign, and the three signs of `sgn`), two two-fold (`4, 5`) and four three-fold (`6, …, 9`).
`P K (chi k)` is the part of a pattern of that kind, `kind K (chi k)` all patterns of that kind.

* **`finrank_kinds`**: the ten kinds have the dimensions `5, 3, 2, 2, 16, 8, 27, 21, 30, 30`, and **`parts_sum`**: every pattern is the sum of its ten parts. `5 + 3 + 2 + 2 + 16 + 8 + 27 + 21 + 30 + 30 = 144`.
* **`pinned_kinds`**: five kinds, `1, 2, 3, 5, 7`, are pinned at every contact in every one of their patterns. **`thirty_six`**: together they are `3 + 2 + 2 + 8 + 21 = 36` dimensions.
* **`reach_kinds`**: each of the other five kinds has a pattern that does not vanish at the wall.
* **`standing_iff`**: the patterns of a one-fold kind are exactly the standing waves of that sign: every move sends them to themselves or to minus themselves.
  So **`seven_standing`**: of the 36 pinned dimensions, `3 + 2 + 2 = 7` are standing waves, the seven of `RH.TwelveRound.ringing_seven`; no pattern of the other 29
  is a standing wave of any sign (**`not_standing`**, from `ε * χ = 0`, `cross`): the cube's moves carry it into other patterns. The five standing waves without a sign reach the wall.
* **`frobenius_pairs`**: the 144 here are the 144 of Frobenius at 11: the icosians of squared length 11 are `120` times the pairs of contacts.

**How it goes.** `P K χ = Σ_g χ(g) R_g`, `R_g` the pattern read after the move `g`. Each character satisfies `χ * χ = (48/d) χ` under the moves' own product (`conv`, a
finite check), so `(d/48) P K χ` is a projection (`P_sq`), and its rank is its trace, `(d/48) Σ_g χ(g) (fixed contacts of g)²` (`trace_P`, `finrank_kind`). A kind is pinned
when, for every two contacts `c, c'`, the characters of the moves taking `c` to `c'` add up to zero (`pinned`, `pinned_fibres`): the part of kind `χ` at `(c, c)` is
`Σ_{c'} F (c', c') · (that sum)`. The kinds whose sums do not vanish are exactly those that occur among the twelve contacts themselves.

**What it teaches.** "Pinned at the wall" alone does not single out seven: on the pairs it holds for 36 dimensions, as for the harmonics in `RH.OneUnit` (35). What singles
out seven is pinned *and standing*: the seven are the cell's standing waves that have a node at every contact. The other 29 pinned dimensions are not standing waves: the
cube's moves carry each into others, so a pattern of them does not keep its nodes where they are when the cell is moved.

**Triviality check.** The finite checks are `decide` over the 48 moves and the 144 pairs; what is proved by hand is that they mean what is said: the parts are projections,
their ranks are the traces, the parts add up to the pattern, the pinned kinds vanish at the walls in every pattern, and the one-fold kinds are the standing waves. That the
ten characters are the irreducible ones is not used; it follows from `parts_sum` with `finrank_kinds` adding up to 144 only as a remark. Why a standing wave with nodes at
the walls holds no share of the coupling is still put in (`RH.OneUnit`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.DrumWalls

open Finset RH.OneUnit RH.TwelveRound

/- The grh-compact port makes the classical instances global; keep the computable ones for the kernel. -/
attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-! ### The contacts and the moves -/

/-- The twelve contacts of a cell of the close packing. -/
abbrev Ct := {v // v ∈ contacts 2}

theorem move_mem : ∀ g : Move, ∀ v ∈ contacts 2, move g v ∈ contacts 2 := by decide +kernel

theorem neg_mem : ∀ v ∈ contacts 2, -v ∈ contacts 2 := by decide +kernel

/-- A move of the cube on the contacts. -/
def act (g : Move) (c : Ct) : Ct := ⟨move g c, move_mem g c c.2⟩

/-- The contact straight across. -/
def opp (c : Ct) : Ct := ⟨-c.1, neg_mem c c.2⟩

theorem act_opp (g : Move) (c : Ct) : act g (opp c) = opp (act g c) := by
  apply Subtype.ext; funext i; simp [act, opp, move]

/-- One move after another: `b` first, then `a`. -/
def mul (a b : Move) : Move := (a.1.trans b.1, fun i => a.2 i * b.2 (a.1 i))

/-- The move back. -/
def inv (a : Move) : Move := (a.1.symm, fun i => a.2 (a.1.symm i))

/-- The move that does nothing. -/
def one : Move := (Equiv.refl _, fun _ => 1)

theorem move_mul (a b : Move) (v : Fin 3 → ℤ) : move (mul a b) v = move a (move b v) := by
  funext i; simp only [move, mul, Equiv.trans_apply, Units.val_mul]; ring

theorem act_mul (a b : Move) (c : Ct) : act (mul a b) c = act a (act b c) := Subtype.ext (move_mul a b c)

theorem act_one (c : Ct) : act one c = c := by
  apply Subtype.ext; funext i; simp [act, one, move]

theorem mul_mul_inv (h g : Move) : mul (mul h g) (inv g) = h := by
  refine Prod.ext (Equiv.ext fun i => by simp [mul, inv]) (funext fun i => ?_)
  simp [mul, inv, mul_assoc, Int.units_mul_self]

theorem mul_inv_mul (k g : Move) : mul (mul k (inv g)) g = k := by
  refine Prod.ext (Equiv.ext fun i => by simp [mul, inv]) (funext fun i => ?_)
  simp [mul, inv, mul_assoc, Int.units_mul_self]

/-- Following every move by `g` is a bijection of the 48 moves. -/
def right (g : Move) : Move ≃ Move := ⟨fun h => mul h g, fun k => mul k (inv g), fun h => mul_mul_inv h g, fun k => mul_inv_mul k g⟩

theorem reindex {M : Type*} [AddCommMonoid M] (g : Move) (f : Move → M) : ∑ h, f (mul h g) = ∑ k, f k := (right g).sum_comp f

/-! ### The ten kinds -/

/-- The sign of a permutation of three, as a product of differences. -/
def psign (p : Equiv.Perm (Fin 3)) : ℤ := ((p 1 : ℤ) - p 0) * ((p 2 : ℤ) - p 0) * ((p 2 : ℤ) - p 1) / 2

theorem psign_eq : ∀ p : Equiv.Perm (Fin 3), psign p = (Equiv.Perm.sign p : ℤ) := by decide +kernel

/-- The one-fold signs, computed with `psign`. -/
def ps (a b : ℕ) (g : Move) : ℤ := (∏ i, (g.2 i : ℤ)) ^ a * psign g.1 ^ b

theorem ps_eq (a b : ℕ) (g : Move) : ps a b g = sgn a b g := by rw [ps, sgn, psign_eq]

/-- The trace of a move on space. -/
def tr (g : Move) : ℤ := ∑ i, if g.1 i = i then (g.2 i : ℤ) else 0

/-- The axes a move keeps, less one. -/
def fx (g : Move) : ℤ := ((univ.filter fun i => g.1 i = i).card : ℤ) - 1

/-- **The ten kinds**, by their characters: no sign, the three signs, the two two-fold and the four three-fold kinds. -/
def chi : Fin 10 → Move → ℤ :=
  ![fun _ => 1, ps 0 1, ps 1 0, ps 1 1, fx, fun g => fx g * ps 1 1 g, fun g => tr g * ps 1 0 g, fun g => tr g * ps 1 1 g, tr, fun g => tr g * ps 0 1 g]

/-- How many directions each kind has. -/
def dimK : Fin 10 → ℕ := ![1, 1, 1, 1, 2, 2, 3, 3, 3, 3]

/-- The dimensions of the ten kinds on the 144 pairs. -/
def dims : Fin 10 → ℕ := ![5, 3, 2, 2, 16, 8, 27, 21, 30, 30]

/-- The kinds that are pinned at the walls. -/
def pinnedK : Finset (Fin 10) := {1, 2, 3, 5, 7}

/-- The one-fold kinds. -/
def oneFold : Finset (Fin 10) := {0, 1, 2, 3}

/-- **`χ * χ = (48/d) χ`** under the moves' own product. -/
theorem conv : ∀ k : Fin 10, ∀ h : Move, ∑ g, chi k g * chi k (mul h (inv g)) = (48 / dimK k : ℕ) * chi k h := by decide +kernel

/-- The traces: `Σ_g χ(g) (fixed contacts)² = 48/d` times the dimension. -/
theorem traces : ∀ k : Fin 10, ∑ g, chi k g * (((contacts 2).filter fun v => move g v = v).card : ℤ) ^ 2 = (48 / dimK k : ℕ) * dims k := by decide +kernel

/-- The characters add up to the moves that do nothing: `Σ_k d_k χ_k(g) = 48` at `one` and `0` elsewhere. -/
theorem columns : ∀ g : Move, ∑ k, (dimK k : ℤ) * chi k g = if g = one then 48 else 0 := by decide +kernel

/-- For the pinned kinds, the characters of the moves taking one contact to another add up to zero. -/
theorem pinned_fibres : ∀ k ∈ pinnedK, ∀ c c' : Ct, ∑ g ∈ univ.filter (fun g => act g c = c'), chi k g = 0 := by decide +kernel

/-- A contact. -/
def c₀ : Ct := ⟨![1, 1, 0], by decide⟩

/-- For the other kinds, the moves that keep a contact have characters adding up to four. -/
theorem reach_fibres : ∀ k ∉ pinnedK, ∑ g ∈ univ.filter (fun g => act g c₀ = c₀), chi k g = 4 := by decide +kernel

/-- The one-fold kinds are signs: multiplicative, the same on a move and its inverse, and `±1`. -/
theorem signs : ∀ k ∈ oneFold, (∀ a b, chi k (mul a b) = chi k a * chi k b) ∧ (∀ a, chi k (inv a) = chi k a) ∧ ∀ a, chi k a * chi k a = 1 := by
  decide +kernel

/-- A one-fold kind and a kind of two or three directions have nothing in common: `ε * χ = 0`. -/
theorem cross : ∀ j ∈ oneFold, ∀ k ∉ oneFold, ∀ h : Move, ∑ g, chi j g * chi k (mul h (inv g)) = 0 := by decide +kernel

/-! ### Patterns -/

variable (K : Type*) [Field K]

/-- A pattern read after the move `g`. -/
def R (g : Move) : (Ct × Ct → K) →ₗ[K] (Ct × Ct → K) := LinearMap.funLeft K K (fun p => (act g p.1, act g p.2))

/-- The part of a pattern of the kind with character `χ`. -/
def P (χ : Move → ℤ) : (Ct × Ct → K) →ₗ[K] (Ct × Ct → K) := ∑ g, (χ g : K) • R K g

/-- The patterns of that kind. -/
def kind (χ : Move → ℤ) : Submodule K (Ct × Ct → K) := LinearMap.range (P K χ)

theorem R_apply (g : Move) (F : Ct × Ct → K) (p : Ct × Ct) : R K g F p = F (act g p.1, act g p.2) := rfl

theorem P_apply (χ : Move → ℤ) (F : Ct × Ct → K) (p : Ct × Ct) : P K χ F p = ∑ g, (χ g : K) * F (act g p.1, act g p.2) := by
  simp only [P, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, R_apply, smul_eq_mul]

/-- **The part is a projection, up to `48/d`.** -/
theorem P_sq (χ : Move → ℤ) (m : ℤ) (h : ∀ k, ∑ g, χ g * χ (mul k (inv g)) = m * χ k) (F : Ct × Ct → K) :
    P K χ (P K χ F) = (m : K) • P K χ F := by
  funext p
  have h' : ∀ k, ∑ g, (χ g : K) * χ (mul k (inv g)) = (m : K) * χ k := fun k => by
    have := congrArg (Int.cast : ℤ → K) (h k); push_cast at this; exact this
  have e : ∀ g, ∑ h, (χ g : K) * ((χ h : K) * F (act (mul h g) p.1, act (mul h g) p.2)) =
      ∑ k, (χ g : K) * ((χ (mul k (inv g)) : K) * F (act k p.1, act k p.2)) := fun g => by
    have := reindex g (fun k => (χ g : K) * ((χ (mul k (inv g)) : K) * F (act k p.1, act k p.2)))
    simp only [mul_mul_inv] at this
    exact this
  simp only [P_apply, Pi.smul_apply, smul_eq_mul, ← act_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun g _ => e g, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ∑ g, (χ g : K) * ((χ (mul k (inv g)) : K) * F (act k p.1, act k p.2)) = (∑ g, (χ g : K) * χ (mul k (inv g))) * F (act k p.1, act k p.2) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun g _ => by ring
  rw [this, h']; ring

/-- **The part of one kind of the part of another**, by their product `χ * ψ`. -/
theorem P_cross (χ ψ : Move → ℤ) (h : ∀ k, ∑ g, χ g * ψ (mul k (inv g)) = 0) (F : Ct × Ct → K) : P K χ (P K ψ F) = 0 := by
  funext p
  have h' : ∀ k, ∑ g, (χ g : K) * ψ (mul k (inv g)) = 0 := fun k => by
    have := congrArg (Int.cast : ℤ → K) (h k); push_cast at this; exact this
  have e : ∀ g, ∑ h, (χ g : K) * ((ψ h : K) * F (act (mul h g) p.1, act (mul h g) p.2)) =
      ∑ k, (χ g : K) * ((ψ (mul k (inv g)) : K) * F (act k p.1, act k p.2)) := fun g => by
    have := reindex g (fun k => (χ g : K) * ((ψ (mul k (inv g)) : K) * F (act k p.1, act k p.2)))
    simp only [mul_mul_inv] at this
    exact this
  simp only [P_apply, Pi.zero_apply, ← act_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun g _ => e g, Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : ∑ g, (χ g : K) * ((ψ (mul k (inv g)) : K) * F (act k p.1, act k p.2)) = (∑ g, (χ g : K) * ψ (mul k (inv g))) * F (act k p.1, act k p.2) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun g _ => by ring
  rw [this, h', zero_mul]

/-- The trace of reading after a move is the number of pairs it keeps. -/
theorem trace_R (g : Move) : LinearMap.trace K _ (R K g) = ((univ.filter fun p : Ct × Ct => (act g p.1, act g p.2) = p).card : K) := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Ct × Ct)), Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, R_apply, Pi.single_apply]
  rw [Finset.sum_boole]

theorem fixed_contacts (g : Move) : (univ.filter fun c : Ct => act g c = c).card = ((contacts 2).filter fun v => move g v = v).card := by
  revert g; decide +kernel

/-- A pair is kept when both its contacts are. -/
theorem fixed_pairs (g : Move) :
    (univ.filter fun p : Ct × Ct => (act g p.1, act g p.2) = p).card = ((contacts 2).filter fun v => move g v = v).card ^ 2 := by
  have e : (univ.filter fun p : Ct × Ct => (act g p.1, act g p.2) = p) = (univ.filter fun c : Ct => act g c = c) ×ˢ (univ.filter fun c : Ct => act g c = c) := by
    ext ⟨a, b⟩; simp [Prod.ext_iff]
  rw [e, card_product, fixed_contacts, sq]

/-- **The trace of the part**: `Σ_g χ(g) (fixed contacts of g)²`. -/
theorem trace_P (χ : Move → ℤ) : LinearMap.trace K _ (P K χ) = ((∑ g, χ g * (((contacts 2).filter fun v => move g v = v).card : ℤ) ^ 2 : ℤ) : K) := by
  rw [P, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, trace_R, fixed_pairs, smul_eq_mul]; push_cast; ring

/-- **The dimension of a kind is its trace over `48/d`.** -/
theorem finrank_kind [CharZero K] (χ : Move → ℤ) (m : ℤ) (hm : m ≠ 0) (h : ∀ k, ∑ g, χ g * χ (mul k (inv g)) = m * χ k) (n : ℕ)
    (ht : ∑ g, χ g * (((contacts 2).filter fun v => move g v = v).card : ℤ) ^ 2 = m * n) : Module.finrank K (kind K χ) = n := by
  have hm' : (m : K) ≠ 0 := by exact_mod_cast hm
  set Q := (m : K)⁻¹ • P K χ with hQ
  have hid : IsIdempotentElem Q := by
    refine LinearMap.ext fun F => ?_
    simp only [hQ, Module.End.mul_apply, LinearMap.smul_apply, map_smul, P_sq K χ m h F, smul_smul]
    congr 1; field_simp
  have hr : LinearMap.range Q = kind K χ := LinearMap.range_smul _ _ (inv_ne_zero hm')
  have htr := (LinearMap.IsIdempotentElem.isProj_range Q hid).trace
  rw [hr] at htr
  rw [hQ, map_smul, trace_P, ht, smul_eq_mul] at htr
  push_cast at htr
  rw [← mul_assoc, inv_mul_cancel₀ hm', one_mul] at htr
  exact_mod_cast htr.symm

/-- **The ten kinds have dimensions `5, 3, 2, 2, 16, 8, 27, 21, 30, 30`.** -/
theorem finrank_kinds [CharZero K] (k : Fin 10) : Module.finrank K (kind K (chi k)) = dims k := by
  have hd : (48 / dimK k : ℕ) ≠ 0 := by revert k; decide
  exact finrank_kind K (chi k) _ (by exact_mod_cast hd) (conv k) (dims k) (traces k)

/-- **Every pattern is the sum of its ten parts.** -/
theorem parts_sum (F : Ct × Ct → K) [CharZero K] : ∑ k, ((dimK k : K) / 48) • P K (chi k) F = F := by
  funext p
  have hc : ∀ g, ∑ k, ((dimK k : K) / 48) * (chi k g : K) = if g = one then 1 else 0 := fun g => by
    have := columns g
    have h' : ∑ k, (dimK k : K) * (chi k g : K) = if g = one then 48 else 0 := by
      have e := congrArg (Int.cast : ℤ → K) this; push_cast at e; rw [e]
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, h']
    split_ifs <;> norm_num
  simp only [Finset.sum_apply, Pi.smul_apply, P_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ g, ∑ k, (dimK k : K) / 48 * ((chi k g : K) * F (act g p.1, act g p.2)) = (if g = one then 1 else 0) * F (act g p.1, act g p.2) := fun g => by
    rw [← hc g, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl fun g _ => this g]
  simp [act_one]

/-! ### The walls -/

/-- **A kind is pinned at the walls** when the characters of the moves from one contact to another add up to zero. -/
theorem pinned (χ : Move → ℤ) (h : ∀ c c' : Ct, ∑ g ∈ univ.filter (fun g => act g c = c'), χ g = 0) (F : Ct × Ct → K) (c : Ct) :
    P K χ F (c, c) = 0 ∧ P K χ F (c, opp c) = 0 := by
  have h' : ∀ c', ∑ g ∈ univ.filter (fun g => act g c = c'), (χ g : K) = 0 := fun c' => by
    have := congrArg (Int.cast : ℤ → K) (h c c'); push_cast at this; exact this
  constructor
  · rw [P_apply, ← Finset.sum_fiberwise univ (fun g => act g c)]
    refine Finset.sum_eq_zero fun c' _ => ?_
    rw [Finset.sum_congr rfl (g := fun g => (χ g : K) * F (c', c')) fun g hg => by rw [(Finset.mem_filter.1 hg).2], ← Finset.sum_mul, h', zero_mul]
  · rw [P_apply, ← Finset.sum_fiberwise univ (fun g => act g c)]
    refine Finset.sum_eq_zero fun c' _ => ?_
    rw [Finset.sum_congr rfl (g := fun g => (χ g : K) * F (c', opp c')) fun g hg => by simp only; rw [act_opp, (Finset.mem_filter.1 hg).2],
      ← Finset.sum_mul, h', zero_mul]

/-- **Five kinds are pinned at every contact, in every one of their patterns.** -/
theorem pinned_kinds (k : Fin 10) (hk : k ∈ pinnedK) (F : Ct × Ct → K) (hF : F ∈ kind K (chi k)) (c : Ct) : F (c, c) = 0 ∧ F (c, opp c) = 0 := by
  obtain ⟨G, rfl⟩ := hF
  exact pinned K (chi k) (pinned_fibres k hk) G c

/-- **The pinned kinds are 36 dimensions.** -/
theorem thirty_six [CharZero K] : ∑ k ∈ pinnedK, Module.finrank K (kind K (chi k)) = 36 := by
  simp only [finrank_kinds]; decide

/-- The part of a pattern at one pair, read off at that pair: the characters of the moves that keep it. -/
theorem reach (χ : Move → ℤ) (c : Ct) : P K χ (Pi.single (c, c) 1) (c, c) = ((∑ g ∈ univ.filter (fun g => act g c = c), χ g : ℤ) : K) := by
  rw [P_apply]; push_cast
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Pi.single_apply, Prod.mk.injEq, and_self]
  split_ifs <;> simp

/-- **Each of the other five kinds reaches the wall**: it has a pattern that does not vanish at `(c₀, c₀)`. -/
theorem reach_kinds [CharZero K] (k : Fin 10) (hk : k ∉ pinnedK) : ∃ F ∈ kind K (chi k), F (c₀, c₀) ≠ 0 :=
  ⟨_, LinearMap.mem_range_self _ (Pi.single (c₀, c₀) 1), by rw [reach, reach_fibres k hk]; norm_num⟩

/-! ### Standing waves -/

/-- **The patterns of a one-fold kind are exactly its standing waves**: every move sends them to themselves, or to minus themselves, by the sign. -/
theorem standing_iff [CharZero K] (ε : Move → ℤ) (hmul : ∀ a b, ε (mul a b) = ε a * ε b) (hinv : ∀ a, ε (inv a) = ε a) (hsq : ∀ a, ε a * ε a = 1)
    (F : Ct × Ct → K) : F ∈ kind K ε ↔ ∀ g, R K g F = (ε g : K) • F := by
  constructor
  · rintro ⟨G, rfl⟩ h
    funext p
    simp only [R_apply, P_apply, Pi.smul_apply, smul_eq_mul, ← act_mul, Finset.mul_sum]
    have := reindex h (fun k => (ε (mul k (inv h)) : K) * G (act k p.1, act k p.2))
    simp only [mul_mul_inv] at this
    rw [this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hmul, hinv]; push_cast; ring
  · intro hF
    refine ⟨(48 : K)⁻¹ • F, ?_⟩
    rw [map_smul]
    have : P K ε F = (48 : K) • F := by
      rw [P, LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, hF, smul_smul]
      have e : ∀ g, ((ε g : K) * ε g) = 1 := fun g => by exact_mod_cast hsq g
      simp only [e, one_smul, Finset.sum_const, Finset.card_univ]
      rw [show Fintype.card Move = 48 by decide, ← Nat.cast_smul_eq_nsmul K]; norm_num
    rw [this, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- **No pattern of two or three directions is a standing wave**, of any sign: the cube's moves carry it into other patterns. -/
theorem not_standing [CharZero K] (k : Fin 10) (hk : k ∉ oneFold) (j : Fin 10) (hj : j ∈ oneFold) (F : Ct × Ct → K) (hF : F ∈ kind K (chi k))
    (hs : ∀ g, R K g F = (chi j g : K) • F) : F = 0 := by
  obtain ⟨G, rfl⟩ := hF
  obtain ⟨-, -, q⟩ := signs j hj
  have h48 : P K (chi j) (P K (chi k) G) = (48 : K) • P K (chi k) G := by
    rw [P, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, hs, smul_smul]
    have e : ∀ g, ((chi j g : K) * chi j g) = 1 := fun g => by exact_mod_cast q g
    simp only [e, one_smul, Finset.sum_const, Finset.card_univ]
    rw [show Fintype.card Move = 48 by decide, ← Nat.cast_smul_eq_nsmul K]; norm_num
  rw [P_cross K (chi j) (chi k) (cross j hj k hk) G] at h48
  have := congrArg (fun F => (48 : K)⁻¹ • F) h48
  simpa [smul_smul] using this.symm

/-- **Seven of the 36 are standing waves.** The pinned one-fold kinds, the three signs, are the standing waves of their sign and have `3 + 2 + 2 = 7` dimensions;
no pattern of the other 29 is a standing wave of any sign; the five standing waves without a sign reach the wall. -/
theorem seven_standing [CharZero K] :
    (∀ k ∈ pinnedK ∩ oneFold, ∀ F, F ∈ kind K (chi k) ↔ ∀ g, R K g F = (chi k g : K) • F) ∧
      ∑ k ∈ pinnedK ∩ oneFold, Module.finrank K (kind K (chi k)) = 7 ∧
      ∑ k ∈ pinnedK \ oneFold, Module.finrank K (kind K (chi k)) = 29 ∧
      (∀ k ∈ pinnedK \ oneFold, ∀ j ∈ oneFold, ∀ F ∈ kind K (chi k), (∀ g, R K g F = (chi j g : K) • F) → F = 0) ∧
      Module.finrank K (kind K (chi 0)) = 5 ∧ (∃ F ∈ kind K (chi 0), F (c₀, c₀) ≠ 0) := by
  refine ⟨fun k hk F => ?_, by simp only [finrank_kinds]; decide, by simp only [finrank_kinds]; decide,
    fun k hk j hj F hF hs => not_standing K k (Finset.mem_sdiff.1 hk).2 j hj F hF hs, finrank_kinds K 0, reach_kinds K 0 (by decide)⟩
  obtain ⟨m, i, q⟩ := signs k (Finset.mem_inter.1 hk).2
  exact standing_iff K (chi k) m i q F

/-! ### The tree's counts and Frobenius -/

/-- The one-fold kinds are the tree's signs, and their dimensions are `ringing_seven`'s. -/
theorem wired : chi 1 = sgn 0 1 ∧ chi 2 = sgn 1 0 ∧ chi 3 = sgn 1 1 ∧ ring48 2 0 0 = 48 * dims 0 ∧ ring48 2 0 1 = 48 * dims 1 ∧ ring48 2 1 0 = 48 * dims 2 ∧
    ring48 2 1 1 = 48 * dims 3 := by
  obtain ⟨-, h0, h1, h2, h3⟩ := ringing_seven
  refine ⟨funext (ps_eq 0 1), funext (ps_eq 1 0), funext (ps_eq 1 1), ?_, ?_, ?_, ?_⟩
  · rw [h0]; rfl
  · rw [h1]; rfl
  · rw [h2]; rfl
  · rw [h3]; rfl

/-- **The 144 are Frobenius's**: the icosians of squared length 11 are 120 times the pairs of contacts. -/
theorem frobenius_pairs : {x : Quaternion ℝ | x ∈ RH.Connect.H4Fold.icosianRing ∧ Quaternion.normSq x = 11}.ncard = 120 * Fintype.card (Ct × Ct) := by
  rw [RH.SeedShell.norm_eleven_ncard, Fintype.card_prod, Fintype.card_coe, ringing_seven.1]

end RH.DrumWalls

end
