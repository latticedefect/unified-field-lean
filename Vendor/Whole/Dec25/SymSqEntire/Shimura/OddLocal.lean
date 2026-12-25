import Vendor.Whole.Dec25.SymSqEntire.Shimura.GaussInterface
import Mathlib.NumberTheory.GaussSum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The local sums at odd primes, for every `n`

`oddLocal : OddLocal`: from Gauss's sign `g(1, p) = √p` (`GaussSign`, the hypothesis inside the statement of `OddLocal`), the
values of `g(n, p^j)` at every odd prime `p`, every exponent `j ≥ 1` and every integer `n`, zero included.

* The even exponents (`oddG_even`) need no sign and no hypothesis: `(y/p^{2i+2})` is the indicator of `p ∤ y`, so the sum is
  the sum over all residues modulo `p^{2i+2}` less the one modulo `p^{2i+1}`.
* The odd exponents (`oddG_odd`): splitting `y = p z + y₀` gives `g(n, p^{2i+1}) = p^{2i} g(n / p^{2i}, p)` when `p^{2i} ∣ n`
  and `0` otherwise, with no hypothesis; and `g(k, p) = (k/p) g(1, p)` for every integer `k` (`oddG_prime`). Gauss's sign
  enters only at the last step, as the value of `g(1, p)`.

**Used by name.** `oddG`, `GaussSign`, `OddValues`, `OddLocal` (`GaussInterface.lean` in this folder), `epsD`
(`Interface.lean`); Mathlib's `AddChar.sum_mulShift`, `ZMod.isPrimitive_stdAddChar`, `gaussSum_mulShift`,
`quadraticChar_sum_zero`, `jacobiSym.pow_right`. **New**: the rest.
-/

set_option autoImplicit false
noncomputable section

namespace RH.GravityLaw.SymSqEntireProof.Shimura

open Complex Finset

namespace OddLoc

/-- `e(ny/N)`, written as in `oddG`. -/
def E (N : ℕ) (n : ℤ) (y : ℕ) : ℂ := cexp (2 * Real.pi * I * (((n : ℝ) * y / N : ℝ) : ℂ))

theorem E_eq (N : ℕ) [NeZero N] (n : ℤ) (y : ℕ) : E N n y = ZMod.stdAddChar ((y : ZMod N) * (n : ZMod N)) := by
  have h : ((y : ZMod N) * (n : ZMod N)) = (((y : ℤ) * n : ℤ) : ZMod N) := by push_cast; ring
  rw [h, ZMod.stdAddChar_coe, E]
  congr 1
  push_cast
  ring

theorem sum_range_zmod (N : ℕ) [NeZero N] (f : ZMod N → ℂ) : ∑ y ∈ range N, f (y : ZMod N) = ∑ a : ZMod N, f a := by
  refine Finset.sum_nbij' (fun y => (y : ZMod N)) ZMod.val (fun _ _ => mem_univ _)
    (fun a _ => mem_range.2 (ZMod.val_lt a)) (fun y hy => ZMod.val_cast_of_lt (mem_range.1 hy))
    (fun a _ => ZMod.natCast_zmod_val a) (fun _ _ => rfl)

/-- Orthogonality: `∑_{y mod N} e(ny/N) = N` if `N ∣ n`, else `0`. -/
theorem sum_E (N : ℕ) [NeZero N] (n : ℤ) : ∑ y ∈ range N, E N n y = if (N : ℤ) ∣ n then (N : ℂ) else 0 := by
  simp only [E_eq]
  rw [sum_range_zmod N fun a => ZMod.stdAddChar (a * (n : ZMod N)),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  split_ifs <;> simp

theorem sum_range_split (p M : ℕ) (f : ℕ → ℂ) :
    ∑ y ∈ range (p * M), f y = ∑ z ∈ range M, ∑ y ∈ range p, f (p * z + y) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem E_split {p M : ℕ} (hp : p ≠ 0) (hM : M ≠ 0) (n : ℤ) (z y : ℕ) :
    E (p * M) n (p * z + y) = E M n z * E (p * M) n y := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp

theorem E_cancel {p M : ℕ} (hM : M ≠ 0) (k : ℤ) (y : ℕ) : E (p * M) (M * k) y = E p k y := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  unfold E
  congr 3
  push_cast
  rw [show (M : ℝ) * k * y = (k * y) * M by ring, mul_div_mul_right _ _ hM']

theorem oddG_eq (n : ℤ) (m : ℕ) : oddG n m = (epsD m)⁻¹ * ∑ y ∈ range m, (jacobiSym y m : ℂ) * E m n y := rfl

/-! ## The symbol at a power of `p` -/

theorem jac_odd (a : ℤ) (p i : ℕ) : jacobiSym a (p ^ (2 * i + 1)) = jacobiSym a p := by
  rw [jacobiSym.pow_right]
  rcases jacobiSym.trichotomy a p with h | h | h <;> rw [h]
  · simp
  · simp
  · rw [pow_succ, pow_mul]; norm_num

theorem jac_even {p : ℕ} (hp : p.Prime) (y i : ℕ) :
    jacobiSym y (p ^ (2 * i + 2)) = if p ∣ y then 0 else 1 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  rw [jacobiSym.pow_right, show 2 * i + 2 = 2 * (i + 1) by ring, pow_mul]
  have hg : ((y : ℤ).gcd p = 1) ↔ ¬ p ∣ y := by
    rw [Int.gcd_natCast_natCast, ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  split_ifs with h
  · rw [jacobiSym.eq_zero_iff_not_coprime.2 (fun h' => hg.1 h' h)]
    simp
  · rw [jacobiSym.sq_one (hg.2 h), one_pow]

theorem eps_odd {p : ℕ} (hp : Odd p) (i : ℕ) : epsD ((p ^ (2 * i + 1) : ℕ) : ℤ) = epsD (p : ℤ) := by
  have h8 : ((p : ℤ) ^ 2) % 4 = 1 := by
    obtain ⟨k, rfl⟩ := hp
    push_cast
    rw [show (2 * (k : ℤ) + 1) ^ 2 = 1 + 4 * (k * k + k) by ring, Int.add_mul_emod_self_left]
    rfl
  have : ((p ^ (2 * i + 1) : ℕ) : ℤ) % 4 = (p : ℤ) % 4 := by
    push_cast
    have h1 : ((p : ℤ) ^ 2) ^ i ≡ 1 ^ i [ZMOD 4] := Int.ModEq.pow i h8
    have h2 := h1.mul_right (p : ℤ)
    rw [one_pow, one_mul, ← pow_mul, ← pow_succ] at h2
    exact h2
  unfold epsD
  rw [this]

theorem eps_even {p : ℕ} (hp : Odd p) (i : ℕ) : epsD ((p ^ (2 * i + 2) : ℕ) : ℤ) = 1 := by
  obtain ⟨k, hk⟩ := hp.pow (n := i + 1)
  have : ((p ^ (2 * i + 2) : ℕ) : ℤ) % 4 = 1 := by
    rw [show p ^ (2 * i + 2) = (p ^ (i + 1)) ^ 2 by ring, hk]
    push_cast
    rw [show (2 * (k : ℤ) + 1) ^ 2 = 1 + 4 * (k * k + k) by ring, Int.add_mul_emod_self_left]
    rfl
  unfold epsD
  rw [if_pos this]

/-! ## Even exponents -/

/-- `g(n, p^{2i+2})`, with no hypothesis. -/
theorem oddG_even {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (n : ℤ) (i : ℕ) :
    oddG n (p ^ (2 * i + 2)) =
      if (p : ℤ) ^ (2 * i + 2) ∣ n then (p : ℂ) ^ (2 * i + 2) - (p : ℂ) ^ (2 * i + 1)
      else if (p : ℤ) ^ (2 * i + 1) ∣ n then -(p : ℂ) ^ (2 * i + 1) else 0 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hM : p ^ (2 * i + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hN : p ^ (2 * i + 2) = p * p ^ (2 * i + 1) := by ring
  have hsum : ∑ y ∈ range (p ^ (2 * i + 2)), (if p ∣ y then E (p ^ (2 * i + 2)) n y else 0) =
      ∑ z ∈ range (p ^ (2 * i + 1)), E (p ^ (2 * i + 1)) n z := by
    rw [hN, sum_range_split]
    refine sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single_of_mem 0 (mem_range.2 hp.pos)]
    · rw [if_pos (by simp), E_split hp.ne_zero hM]
      simp [E]
    · intro y hy h0
      rw [if_neg]
      rw [Nat.dvd_add_right (Dvd.intro _ rfl)]
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) (mem_range.1 hy)
  have hsplit : ∑ y ∈ range (p ^ (2 * i + 2)), (jacobiSym y (p ^ (2 * i + 2)) : ℂ) * E (p ^ (2 * i + 2)) n y =
      ∑ y ∈ range (p ^ (2 * i + 2)), E (p ^ (2 * i + 2)) n y -
        ∑ y ∈ range (p ^ (2 * i + 2)), (if p ∣ y then E (p ^ (2 * i + 2)) n y else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [jac_even hp]
    split_ifs <;> simp
  rw [oddG_eq, eps_even (hp.odd_of_ne_two h2), hsplit, hsum, sum_E, sum_E, inv_one, one_mul]
  push_cast
  by_cases h : (p : ℤ) ^ (2 * i + 2) ∣ n
  · rw [if_pos h, if_pos h, if_pos ((pow_dvd_pow _ (by omega)).trans h)]
  · rw [if_neg h, if_neg h]
    split_ifs <;> simp

/-! ## Odd exponents -/

/-- `g(n, p^{2i+1}) = p^{2i} g(n / p^{2i}, p)` if `p^{2i} ∣ n`, else `0`; no hypothesis. -/
theorem oddG_odd {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (n : ℤ) (i : ℕ) :
    oddG n (p ^ (2 * i + 1)) =
      if (p : ℤ) ^ (2 * i) ∣ n then (p : ℂ) ^ (2 * i) * oddG (n / (p : ℤ) ^ (2 * i)) p else 0 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hM : p ^ (2 * i) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have key : ∑ y ∈ range (p ^ (2 * i + 1)), (jacobiSym y (p ^ (2 * i + 1)) : ℂ) * E (p ^ (2 * i + 1)) n y =
      (∑ z ∈ range (p ^ (2 * i)), E (p ^ (2 * i)) n z) *
        ∑ y ∈ range p, (jacobiSym y p : ℂ) * E (p * p ^ (2 * i)) n y := by
    simp only [jac_odd]
    rw [show p ^ (2 * i + 1) = p * p ^ (2 * i) by ring, sum_range_split, Finset.sum_mul]
    refine sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [E_split hp.ne_zero hM, jacobiSym.mod_left' (a₂ := (y : ℤ)) (by push_cast; simp)]
    ring
  rw [oddG_eq, eps_odd (hp.odd_of_ne_two h2), key, sum_E]
  push_cast
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have hE : ∀ y, E (p * p ^ (2 * i)) ((p : ℤ) ^ (2 * i) * k) y = E p k y := fun y => by
      have := E_cancel (p := p) hM k y
      push_cast at this
      exact this
    rw [Int.mul_ediv_cancel_left _ (pow_ne_zero _ (Int.natCast_ne_zero.2 hp.ne_zero)), oddG_eq]
    simp only [hE]
    ring
  · simp

/-- `g(k, p) = (k/p) g(1, p)` for every integer `k`; no hypothesis. -/
theorem oddG_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (k : ℤ) : oddG k p = (jacobiSym k p : ℂ) * oddG 1 p := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  set χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) with hχ
  have hJ : ∀ a : ℤ, (jacobiSym a p : ℂ) = χ (a : ZMod p) := fun a => by
    rw [← jacobiSym.legendreSym.to_jacobiSym]; rfl
  have hS : ∀ k : ℤ, ∑ y ∈ range p, (jacobiSym y p : ℂ) * E p k y =
      gaussSum χ (AddChar.mulShift ZMod.stdAddChar (k : ZMod p)) := fun k => by
    rw [gaussSum, ← sum_range_zmod p]
    refine sum_congr rfl fun y _ => ?_
    rw [hJ, E_eq, AddChar.mulShift_apply, mul_comm (y : ZMod p) (k : ZMod p), Int.cast_natCast]
  rw [oddG_eq, oddG_eq, hS, hS, hJ, Int.cast_one, AddChar.mulShift_one, mul_left_comm]
  congr 1
  by_cases hk : (k : ZMod p) = 0
  · rw [hk, AddChar.mulShift_zero, MulChar.map_zero, zero_mul, gaussSum]
    have h0 := quadraticChar_sum_zero (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
    have h1 := congrArg (Int.cast : ℤ → ℂ) h0
    push_cast at h1
    simpa [hχ] using h1
  · obtain ⟨a, ha⟩ := (isUnit_iff_ne_zero.2 hk)
    rw [← ha, ← gaussSum_mulShift χ ZMod.stdAddChar a, ← mul_assoc]
    have hq : χ (a : ZMod p) * χ (a : ZMod p) = 1 := by
      have := quadraticChar_sq_one (F := ZMod p) (a := (a : ZMod p)) a.ne_zero
      have h1 := congrArg (Int.cast : ℤ → ℂ) this
      push_cast at h1
      rw [← sq]
      simpa [hχ] using h1
    rw [hq, one_mul]

end OddLoc

/-- **Piece 3 of the interface**: the values of `g(n, p^j)` at every odd prime, for every integer `n`, from Gauss's sign. -/
theorem oddLocal : OddLocal := by
  intro hG p hp h2 n i
  refine ⟨?_, OddLoc.oddG_even hp h2 n i⟩
  rw [OddLoc.oddG_odd hp h2, OddLoc.oddG_prime hp h2, hG p hp h2]
  split_ifs <;> ring

end RH.GravityLaw.SymSqEntireProof.Shimura

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.oddLocal
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.OddLoc.oddG_even
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.OddLoc.oddG_odd
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.OddLoc.oddG_prime
