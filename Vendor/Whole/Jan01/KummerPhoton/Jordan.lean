import Vendor.Whole.Dec27.Collatz.Holonomy

/-!
# A Jordan block has the traces of a scalar; its power minus the scalar reads the corner

Mined from OpenAI's release of 31 December 2026, "The arithmetic tensor curve", paper V ("Weight–monodromy and Frobenius
semisimplicity from one coefficient prime"), §1: `!![1, 0; 0, 1]` and `!![1, 1; 0, 1]` give the same trace in every power,
yet `U^m − 1` has `m` in its corner. An Euler factor can miss a Jordan block; Frobenius semisimplicity is a statement about
that corner.

**Proved here.**
* **`jordan_pow_succ`**: `!![a, b; 0, a]^(m+1) = !![a^(m+1), (m + 1) a^m b; 0, a^(m+1)]` over every commutative ring.
* **`jordan_trace`**: every power has the trace of the scalar `a`, whatever `b` is.
* **`jordan_detect`**: over a domain, with `a ≠ 0` and `m + 1 ≠ 0` in the ring, `!![a, b; 0, a]^(m+1)` is the scalar
  `a^(m+1)` exactly when `b = 0`. **`jordan_detect_charZero`**: the same in characteristic zero for every `m`.
* **The join to the Collatz holonomy** (`RH.Collatz.holo`, `Holonomy.lean`). **`holo_mod_jordan`**: mod a prime `ℓ` dividing
  the gap `2^k − 3^m` the holonomy is the Jordan matrix `!![2^k, S; 0, 2^k]`, `S` its corner. **`holo_power_test`**: for
  `ℓ ≠ 2` and `ℓ ∤ j + 1`, the `(j+1)`-th power of the holonomy mod `ℓ` is scalar exactly when the holonomy mod `ℓ` is
  scalar, which `RH.Collatz.holo_scalar_mod_iff` reads as `ℓ ∣ S`.

**What it teaches.** The tree's Collatz corner `S` is the object OpenAI's weight–monodromy proof spends its effort reading:
an extension class that no trace of any power sees (`RH.Collatz.holo_trace_eq_of_count`, and `jordan_trace` here), read by
"power minus scalar". At a prime of the gap the cycle test is a test of Frobenius semisimplicity.

**Not proved here.** `cycle_iff_holo_scalar` is stated mod the whole gap `2^K − 3^m`, which need not be prime; this file
does not pass from the primes of the gap to the gap (that would need the prime-power parts, where the power test changes).
So the join is prime by prime: at each prime of the gap, the power test and the scalar test agree.
-/

set_option autoImplicit false

noncomputable section

namespace RH.KummerPhoton

open Matrix

variable {R : Type*} [CommRing R]

/-- **Powers of a Jordan block.** -/
theorem jordan_pow_succ (a b : R) (m : ℕ) :
    !![a, b; 0, a] ^ (m + 1) = !![a ^ (m + 1), ((m : R) + 1) * a ^ m * b; 0, a ^ (m + 1)] := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ] <;> ring

/-- **Every trace of every power is that of the scalar**: the corner `b` is invisible. -/
theorem jordan_trace (a b : R) (m : ℕ) : (!![a, b; 0, a] ^ m).trace = (!![a, 0; 0, a] ^ m).trace := by
  cases m with
  | zero => simp
  | succ m => rw [jordan_pow_succ, jordan_pow_succ]; simp [Matrix.trace_fin_two]

/-- **Power minus scalar reads the corner.** -/
theorem jordan_sub (a b : R) (m : ℕ) :
    !![a, b; 0, a] ^ (m + 1) - a ^ (m + 1) • (1 : Matrix (Fin 2) (Fin 2) R) =
      !![0, ((m : R) + 1) * a ^ m * b; 0, 0] := by
  rw [jordan_pow_succ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **The power test detects the Jordan block.** -/
theorem jordan_detect [IsDomain R] {a b : R} (ha : a ≠ 0) {m : ℕ} (hm : (m : R) + 1 ≠ 0) :
    !![a, b; 0, a] ^ (m + 1) = a ^ (m + 1) • (1 : Matrix (Fin 2) (Fin 2) R) ↔ b = 0 := by
  rw [jordan_pow_succ]
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp at h01
    rcases h01 with (h | h) | h
    · exact absurd h hm
    · exact absurd h.1 ha
    · exact h
  · rintro rfl
    ext i j
    fin_cases i <;> fin_cases j <;> simp

theorem jordan_detect_charZero [IsDomain R] [CharZero R] {a b : R} (ha : a ≠ 0) (m : ℕ) :
    !![a, b; 0, a] ^ (m + 1) = a ^ (m + 1) • (1 : Matrix (Fin 2) (Fin 2) R) ↔ b = 0 :=
  jordan_detect ha (by exact_mod_cast Nat.succ_ne_zero m)

/-! ## The join to the Collatz holonomy -/

open RH.Collatz

/-- **Mod a prime of the gap the holonomy is a Jordan matrix** with the corner `S`. -/
theorem holo_mod_jordan (ε : ℕ → Bool) (k ℓ : ℕ) (hgap : (ℓ : ℤ) ∣ 2 ^ k - 3 ^ patOdd ε k) :
    (holo ε k).map (Int.castRingHom (ZMod ℓ)) =
      !![(2 : ZMod ℓ) ^ k, ((patGap ε k : ℤ) : ZMod ℓ); 0, (2 : ZMod ℓ) ^ k] := by
  have e1 : (((2 : ℤ) ^ k - 3 ^ patOdd ε k : ℤ) : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).2 hgap
  push_cast at e1
  rw [holo_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  linear_combination -e1

/-- **At a prime `ℓ ≠ 2` of the gap, with `ℓ ∤ j + 1`, a power of the holonomy is scalar exactly when the holonomy is**,
and by `holo_scalar_mod_iff` exactly when `ℓ` divides the corner. -/
theorem holo_power_test (ε : ℕ → Bool) (k ℓ j : ℕ) [Fact ℓ.Prime] (h2 : ℓ ≠ 2)
    (hgap : (ℓ : ℤ) ∣ 2 ^ k - 3 ^ patOdd ε k) (hj : ((j : ZMod ℓ) + 1) ≠ 0) :
    ((holo ε k).map (Int.castRingHom (ZMod ℓ))) ^ (j + 1) =
        ((2 : ZMod ℓ) ^ k) ^ (j + 1) • (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ↔
      (ℓ : ℤ) ∣ patGap ε k := by
  have h2ne : ((2 : ZMod ℓ) ^ k) ≠ 0 := by
    apply pow_ne_zero
    intro h
    have : (ℓ : ℕ) ∣ 2 := by
      have h' : (((2 : ℤ)) : ZMod ℓ) = 0 := by exact_mod_cast h
      exact Int.natCast_dvd_natCast.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 ℓ).1 h')
    have hp := (Fact.out : ℓ.Prime)
    rcases (Nat.dvd_prime Nat.prime_two).1 this with h | h
    · exact hp.one_lt.ne' h
    · exact h2 h
  rw [holo_mod_jordan ε k ℓ hgap, jordan_detect h2ne hj, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The same test read through the tree's `holo_scalar_mod_iff`: a power is scalar mod `ℓ` exactly when the holonomy is. -/
theorem holo_power_iff_scalar (ε : ℕ → Bool) (k ℓ j : ℕ) [Fact ℓ.Prime] (h2 : ℓ ≠ 2)
    (hgap : (ℓ : ℤ) ∣ 2 ^ k - 3 ^ patOdd ε k) (hj : ((j : ZMod ℓ) + 1) ≠ 0) :
    ((holo ε k).map (Int.castRingHom (ZMod ℓ))) ^ (j + 1) =
        ((2 : ZMod ℓ) ^ k) ^ (j + 1) • (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ↔
      (holo ε k).map (Int.castRingHom (ZMod ℓ)) = ((2 : ZMod ℓ) ^ k) • (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) := by
  rw [holo_power_test ε k ℓ j h2 hgap hj, holo_scalar_mod_iff]
  exact ⟨fun h => ⟨hgap, h⟩, fun h => h.2⟩

end RH.KummerPhoton

#print axioms RH.KummerPhoton.jordan_pow_succ
#print axioms RH.KummerPhoton.jordan_trace
#print axioms RH.KummerPhoton.jordan_sub
#print axioms RH.KummerPhoton.jordan_detect
#print axioms RH.KummerPhoton.jordan_detect_charZero
#print axioms RH.KummerPhoton.holo_mod_jordan
#print axioms RH.KummerPhoton.holo_power_test
#print axioms RH.KummerPhoton.holo_power_iff_scalar
