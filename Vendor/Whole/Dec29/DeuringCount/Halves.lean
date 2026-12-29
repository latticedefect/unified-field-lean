import Vendor.Whole.Dec29.WeilES.DeuringSelberg
import Vendor.Whole.Dec29.WeilFamily.UniversalCurve

/-!
# Deuring's count is an upper bound together with a class number relation

Tom, 2026-12-29: "prove Deuring's count by trace then".

`RH.WeilES.DeuringCount p` (`DeuringSelberg.lean`) says that for every `t` with `t² < 4p` the number of short Weierstrass
models `(A, B) ∈ 𝔽_p²`, `4A³ + 27B² ≠ 0`, with trace of Frobenius `t` is `(p − 1)/2 · H(4p − t²)`. Every model has its
trace in the Hasse range (`RH.WeilES.trace_mem_hasseRange`), and there are `p² − p` models (`RH.WeilFamily.card_points`).
So the counts sum to `p² − p` over the Hasse range, and the statement splits into two halves of different kinds:

* `DeuringUpper p`, a statement about curves: for each `t`, the number of models with trace `t` is at most
  `(p − 1)/2 · H(4p − t²)`;
* `KHPrime p`, a statement about binary quadratic forms alone: `Σ_{t² < 4p} H(4p − t²) = 2p`, the Kronecker–Hurwitz
  class number relation at a prime (`Σ_{t² ≤ 4n} H(4n − t²) = Σ_{n = ad} max(a, d)` at `n = p`).

Proved:
* `sum_card_modelsWithTrace`: `Σ_{t ∈ hasseRange p} #(modelsWithTrace p t) = p² − p`;
* **`deuringCount_iff_upper`**: `DeuringCount p ↔ DeuringUpper p ∧ KHPrime p`. Nonnegative gaps that sum to zero all
  vanish. The converse is the sum;
* `deuringCount_iff_lower`: the same with the lower bound `DeuringLower p`;
* `deuringCount_of_upper_of_le`: `DeuringUpper p` and the one-sided relation `KHPrimeLe p` (`Σ H(4p − t²) ≤ 2p`) give
  both `DeuringCount p` and `KHPrime p`: the counts are squeezed between `Σ` of the bounds and `p² − p`;
* `khPrime_iff_hurwitz12`: `KHPrime p ↔ Σ_{t ∈ hasseRange p} 12H(4p − t²) = 24p`, in the tree's integer `hurwitz12`;
* **`kh_hurwitz12_small`**, **`khPrime_small`**: the class number relation at every prime `5 ≤ p ≤ 61`, by the kernel
  on `hurwitz12`. **`deuringUpper_small`**: `DeuringUpper p` at `p ≤ 19`, from `deuringCount_small`.
-/

set_option autoImplicit false

noncomputable section

open Finset RH.TowerCancellation RH.LefschetzTau RH.WeilES

namespace RH.DeuringCount

/-! ## The two halves -/

/-- **The Kronecker–Hurwitz class number relation at `p`**: `Σ_{t² < 4p} H(4p − t²) = 2p`, with `H` the Hurwitz class
number `RH.WeilES.hurwitzH = hurwitz12 / 12`. It is `Σ_{t² ≤ 4n} H(4n − t²) = Σ_{n = ad} max(a, d)` at `n = p` prime
(no `t² = 4p` term, and `max(1, p) + max(p, 1) = 2p`). -/
def KHPrime (p : ℕ) : Prop :=
  ((hasseRange p).map fun t => hurwitzH (4 * p - t ^ 2).toNat).sum = 2 * p

/-- **Deuring's upper bound at `p`**: for every `t` with `t² < 4p`, at most `(p − 1)/2 · H(4p − t²)` short Weierstrass
models over `𝔽_p` have trace `t`. Classically: the `𝔽_p`-classes `E` with `a_E = t`, weighted by `1/#Aut(E)`, inject
into the classes of positive definite binary forms of discriminant `t² − 4p` (weighted by `1/#Aut`), through a lift of
`(E, π_E)` to characteristic `0` and the period lattice of the lift (`LiftLattice.lean`). -/
def DeuringUpper (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ t ∈ hasseRange p, ((modelsWithTrace p t).card : ℚ) ≤ ((p : ℚ) - 1) / 2 * hurwitzH (4 * p - t ^ 2).toNat

/-- **Deuring's lower bound at `p`**: for every `t` with `t² < 4p`, at least `(p − 1)/2 · H(4p − t²)` models have
trace `t`. Classically: reduction of CM curves (Deuring's reduction theorem). -/
def DeuringLower (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ t ∈ hasseRange p, ((p : ℚ) - 1) / 2 * hurwitzH (4 * p - t ^ 2).toNat ≤ ((modelsWithTrace p t).card : ℚ)

/-! ## The total -/

section Total

variable (p : ℕ) [hp : Fact p.Prime]

theorem two_ne_zero_zmod (h5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  exact Ring.two_ne_zero hF

theorem three_ne_zero_zmod (h5 : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

/-- The nonsingular models. -/
def nonsingular : Finset (ZMod p × ZMod p) := univ.filter fun ab => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0

/-- **There are `p² − p` nonsingular models** (`RH.WeilFamily.card_points`). -/
theorem card_nonsingular (h5 : 5 ≤ p) : ((nonsingular p).card : ℚ) = (p : ℚ) ^ 2 - p := by
  have h := RH.WeilFamily.card_points (F := ZMod p) (two_ne_zero_zmod p h5) (three_ne_zero_zmod p h5)
  rw [Fintype.card_subtype, ZMod.card] at h
  have hle : p ≤ p ^ 2 := by nlinarith [hp.out.one_lt]
  have h' : ((nonsingular p).card : ℚ) = ((p ^ 2 - p : ℕ) : ℚ) := by
    unfold nonsingular; exact_mod_cast h
  rw [h', Nat.cast_sub hle]
  push_cast
  ring

/-- **The counts by trace sum to `p² − p`** over the Hasse range. -/
theorem sum_card_modelsWithTrace (h5 : 5 ≤ p) :
    ((hasseRange p).map fun t => ((modelsWithTrace p t).card : ℚ)).sum = (p : ℚ) ^ 2 - p := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p h5
  rw [← List.sum_toFinset _ (nodup_hasseRange p), ← card_nonsingular p h5]
  have hmaps : ((nonsingular p : Set (ZMod p × ZMod p))).MapsTo
      (fun ab => (shortW ab.1 ab.2).traceOfFrobenius) ((hasseRange p).toFinset : Set ℤ) := by
    intro ab hab
    have hab' : 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0 := (Finset.mem_filter.1 hab).2
    exact List.mem_toFinset.2 (trace_mem_hasseRange p h2 ab.1 ab.2 hab')
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold modelsWithTrace nonsingular
  rw [Finset.filter_filter]

end Total

/-! ## Deuring's count is the upper bound and the class number relation -/

section Iff

variable (p : ℕ) [hp : Fact p.Prime]

theorem hurwitzH_nonneg (D : ℕ) : 0 ≤ hurwitzH D := by
  unfold hurwitzH; positivity

/-- Nonnegative terms of a list over a duplicate-free list that sum to zero all vanish. -/
theorem forall_eq_zero_of_sum_eq_zero {l : List ℤ} (hl : l.Nodup) {g : ℤ → ℚ} (hg : ∀ t ∈ l, 0 ≤ g t)
    (hs : (l.map g).sum = 0) : ∀ t ∈ l, g t = 0 := by
  rw [← List.sum_toFinset _ hl] at hs
  intro t ht
  exact (Finset.sum_eq_zero_iff_of_nonneg fun t ht => hg t (List.mem_toFinset.1 ht)).1 hs t
    (List.mem_toFinset.2 ht)

/-- A list sum of differences is the difference of the list sums. -/
theorem list_sum_map_sub (l : List ℤ) (f g : ℤ → ℚ) :
    (l.map fun t => f t - g t).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

omit hp in
/-- The sum of `(p − 1)/2 · H(4p − t²)` over the Hasse range is `(p − 1)/2` times the class number sum. -/
theorem sum_main_term : ((hasseRange p).map fun t => ((p : ℚ) - 1) / 2 * hurwitzH (4 * p - t ^ 2).toNat).sum =
    ((p : ℚ) - 1) / 2 * ((hasseRange p).map fun t => hurwitzH (4 * p - t ^ 2).toNat).sum := by
  rw [← List.sum_map_mul_left]

theorem pred_ne_zero : ((p : ℚ) - 1) ≠ 0 := by
  have : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  linarith

/-- **Deuring's count is the upper bound together with the Kronecker–Hurwitz relation**, at every prime `p ≥ 5`. -/
theorem deuringCount_iff_upper (h5 : 5 ≤ p) : DeuringCount p ↔ DeuringUpper p ∧ KHPrime p := by
  have htot := sum_card_modelsWithTrace p h5
  constructor
  · intro hD
    refine ⟨fun t ht => (hD t ht).le, ?_⟩
    have e : ((hasseRange p).map fun t => ((modelsWithTrace p t).card : ℚ)).sum =
        ((hasseRange p).map fun t => ((p : ℚ) - 1) / 2 * hurwitzH (4 * p - t ^ 2).toNat).sum :=
      congrArg List.sum (List.map_congr_left fun t ht => hD t ht)
    rw [e, sum_main_term] at htot
    unfold KHPrime
    have hp1 := pred_ne_zero p
    apply mul_left_cancel₀ (div_ne_zero hp1 (two_ne_zero : (2 : ℚ) ≠ 0))
    rw [htot]
    field_simp
  · rintro ⟨hU, hK⟩
    set g : ℤ → ℚ := fun t => ((p : ℚ) - 1) / 2 * hurwitzH (4 * p - t ^ 2).toNat - (modelsWithTrace p t).card
      with hg
    have hg0 : ∀ t ∈ hasseRange p, 0 ≤ g t := fun t ht => by
      simp only [hg]; linarith [hU t ht]
    have hsum : ((hasseRange p).map g).sum = 0 := by
      simp only [hg]
      rw [list_sum_map_sub, sum_main_term, htot]
      unfold KHPrime at hK
      rw [hK]
      ring
    unfold DeuringCount
    intro t ht
    have := forall_eq_zero_of_sum_eq_zero (nodup_hasseRange p) hg0 hsum t ht
    simp only [hg] at this
    linarith

/-- **Deuring's count is the lower bound together with the Kronecker–Hurwitz relation**, at every prime `p ≥ 5`. -/
theorem deuringCount_iff_lower (h5 : 5 ≤ p) : DeuringCount p ↔ DeuringLower p ∧ KHPrime p := by
  have htot := sum_card_modelsWithTrace p h5
  constructor
  · intro hD
    refine ⟨fun t ht => (hD t ht).ge, ((deuringCount_iff_upper p h5).1 hD).2⟩
  · rintro ⟨hL, hK⟩
    set g : ℤ → ℚ := fun t => ((modelsWithTrace p t).card : ℚ) - ((p : ℚ) - 1) / 2 * hurwitzH (4 * p - t ^ 2).toNat
      with hg
    have hg0 : ∀ t ∈ hasseRange p, 0 ≤ g t := fun t ht => by
      simp only [hg]; linarith [hL t ht]
    have hsum : ((hasseRange p).map g).sum = 0 := by
      simp only [hg]
      rw [list_sum_map_sub, sum_main_term, htot]
      unfold KHPrime at hK
      rw [hK]
      ring
    unfold DeuringCount
    intro t ht
    have := forall_eq_zero_of_sum_eq_zero (nodup_hasseRange p) hg0 hsum t ht
    simp only [hg] at this
    linarith

/-- **The one-sided class number relation at `p`**: `Σ_{t² < 4p} H(4p − t²) ≤ 2p` (what the multiplicities of
`Φ_p(X, X)` give without transversality). -/
def KHPrimeLe (p : ℕ) : Prop :=
  ((hasseRange p).map fun t => hurwitzH (4 * p - t ^ 2).toNat).sum ≤ 2 * p

/-- **The upper bound and the one-sided relation already give Deuring's count, and the full relation**: the counts sum
to `p² − p`, each is at most `(p − 1)/2 · H(4p − t²)`, and these sum to at most `p² − p`. -/
theorem deuringCount_of_upper_of_le (h5 : 5 ≤ p) (hU : DeuringUpper p) (hK : KHPrimeLe p) :
    DeuringCount p ∧ KHPrime p := by
  have htot := sum_card_modelsWithTrace p h5
  set g : ℤ → ℚ := fun t => ((p : ℚ) - 1) / 2 * hurwitzH (4 * p - t ^ 2).toNat - (modelsWithTrace p t).card
    with hg
  have hg0 : ∀ t ∈ hasseRange p, 0 ≤ g t := fun t ht => by
    simp only [hg]; linarith [hU t ht]
  have hp1 : (0 : ℚ) ≤ ((p : ℚ) - 1) / 2 := by
    have : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
    linarith
  have hle : ((hasseRange p).map g).sum ≤ 0 := by
    simp only [hg]
    rw [list_sum_map_sub, sum_main_term, htot]
    unfold KHPrimeLe at hK
    nlinarith [mul_le_mul_of_nonneg_left hK hp1]
  have hge : 0 ≤ ((hasseRange p).map g).sum := by
    rw [← List.sum_toFinset _ (nodup_hasseRange p)]
    exact Finset.sum_nonneg fun t ht => hg0 t (List.mem_toFinset.1 ht)
  have hsum : ((hasseRange p).map g).sum = 0 := le_antisymm hle hge
  have hD : DeuringCount p := by
    unfold DeuringCount
    intro t ht
    have := forall_eq_zero_of_sum_eq_zero (nodup_hasseRange p) hg0 hsum t ht
    simp only [hg] at this
    linarith
  exact ⟨hD, ((deuringCount_iff_upper p h5).1 hD).2⟩

/-- With the class number relation, Deuring's count is the upper bound alone. -/
theorem deuringCount_of_upper (h5 : 5 ≤ p) (hK : KHPrime p) (hU : DeuringUpper p) : DeuringCount p :=
  (deuringCount_iff_upper p h5).2 ⟨hU, hK⟩

end Iff

/-! ## The class number relation in the tree's integers, and the kernel's check -/

/-- `KHPrime p` in the tree's integer `hurwitz12`: `Σ_{t² < 4p} 12H(4p − t²) = 24p`. -/
theorem khPrime_iff_hurwitz12 (p : ℕ) :
    KHPrime p ↔ ((hasseRange p).map fun t => RH.Gross23.hurwitz12 (4 * p - t ^ 2).toNat).sum = 24 * p := by
  have e : ((hasseRange p).map fun t => hurwitzH (4 * p - t ^ 2).toNat).sum =
      (1 / 12) * ((((hasseRange p).map fun t => RH.Gross23.hurwitz12 (4 * p - t ^ 2).toNat).sum : ℕ) : ℚ) := by
    rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, hurwitzH]
    ring
  unfold KHPrime
  rw [e]
  generalize ((hasseRange p).map fun t => RH.Gross23.hurwitz12 (4 * p - t ^ 2).toNat).sum = S
  constructor
  · intro h
    have h' : (S : ℚ) = ((24 * p : ℕ) : ℚ) := by
      push_cast; linear_combination 12 * h
    exact_mod_cast h'
  · intro h
    rw [h]
    push_cast
    ring

/-- **The Kronecker–Hurwitz relation at every prime `5 ≤ p ≤ 61`**, by the kernel on `hurwitz12`:
`Σ_{t² < 4p} 12H(4p − t²) = 24p`. -/
theorem kh_hurwitz12_small : ∀ p ∈ [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61],
    ((hasseRange p).map fun t => RH.Gross23.hurwitz12 (4 * p - t ^ 2).toNat).sum = 24 * p := by
  decide +kernel

theorem khPrime_small (p : ℕ) (hmem : p ∈ [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]) :
    KHPrime p :=
  (khPrime_iff_hurwitz12 p).2 (kh_hurwitz12_small p hmem)

/-- **Deuring's upper bound at `p ∈ {5, …, 19}`**, from the kernel's `deuring_count` (`deuringCount_small`). -/
theorem deuringUpper_small (p : ℕ) [Fact p.Prime] (hmem : p ∈ [5, 7, 11, 13, 17, 19]) : DeuringUpper p := by
  have h5 : 5 ≤ p := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
  exact ((deuringCount_iff_upper p h5).1 (deuringCount_small p hmem)).1

end RH.DeuringCount
