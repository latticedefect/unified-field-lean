import Vendor.Whole.Dec27.Collatz.CycleFiveEvery
import Vendor.Whole.Nov21.IcosianTower.IcosianTower

/-!
# The tower of 5 is the icosian tower: a cycle in the cyclotomic `ℤ₅`-tower

Tom, 2026-12-27: "we should have this as well with icosians and isoawa cylcotomic functions". The tree's icosian tower
(`RH.IcosianTower`, 21 November) is the cyclotomic `ℤ₅`-tower over `ℚ(√5)`: `layer n` is the maximal real subfield of
`ℚ(ζ_{5^{n+1}})`, and it proves that 2 is a primitive root mod every `5^{n+1}` (`two_order`, by lifting the exponent,
`v5_sixteen`) and that 2 is inert in every layer (`two_inert`).

**The order is the icosian tower's** (§1). `5^{n+1} ∣ 2^K − 1 ⟺ 4 · 5ⁿ ∣ K` is `RH.IcosianTower.two_order` (**`tower_order_is_icosian`**):
the order theorem of `CycleFiveTower` is the icosian tower's, read at `e = n + 1`.

**3 in the tower** (§2). 3 is a primitive root mod every `5^{n+1}` (**`three_order`**): `3 ≡ 2^a` (`three_is_two_pow`) with
`a ≡ 3 mod 4` and, from `n ≥ 1`, `a ≡ 7 mod 20`, so `a` is prime to `4 · 5ⁿ`. So 3 is inert in every layer, as 2 is
(**`three_inert`**: no `3^k`, `0 < k < 2 · 5ⁿ`, is `±1`), and a Hecke eigenvalue `λ` at 3 base-changes to `dk λ 3 (2 · 5ⁿ)` in layer `n`,
inside Ramanujan's bound when `λ` is (`towerRungThree_sq_le`, from `RH.IcosianTower.dk_sq_le`).

**The cycle in the Galois tower** (§3). With `σ_p` the automorphism of `ℚ(ζ_{5^{n+1}})` that Mathlib's
`IsCyclotomicExtension.autEquivPow` attaches to the unit `p` (`frobAt`; it sends `ζ` to `ζ^p`, Frobenius at `p`):
`σ₂^K = σ₃^m ⟺ 5^{n+1} ∣ 2^K − 3^m` (**`frob_pow_eq_iff`**). The gap of a cycle is the depth in the cyclotomic `ℤ₅`-tower to which
its two Frobenius powers agree: `σ₂^K = σ₃^m` on `ℚ(ζ_{5^{n+1}})` exactly when `n + 1 ≤ v₅(2^K − 3^m)` (**`gap_depth`**). `σ₂`
has order `4 · 5ⁿ`, the whole Galois group's (`frob_two_order`).

**The test at every layer** (§4). **`cycle_icosian`**: at every layer `n` there is an exponent `a` with `3 ≡ 2^a mod 5^{n+1}`
such that every cycle on whose layer `σ₂^K = σ₃^m` has `K ≡ am mod 4 · 5ⁿ` and its sum of powers of 2 vanishing mod `5^{n+1}`.
`1 → 2 → 1` is in no layer: `σ₂² ≠ σ₃` at every `n` (`trivial_cycle_off_tower`).

**Triviality check.** §1 is `two_order` and `orderOf_dvd_iff_pow_eq_one`; §3 transports a congruence through `autEquivPow`. What
is added is the reading: the 5-part of a cycle's gap is how far up the icosian (cyclotomic `ℤ₅`) tower Frobenius at 2 to the `K`
agrees with Frobenius at 3 to the `m`. **Not here:** the icosian classes over a layer and their Hecke operators; Iwasawa's
`μ = λ = 0` (`RH.IcosianTower.IwasawaZero`, open in the tree).
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset RH.IcosianTower Polynomial

instance five_pow_neZero (n : ℕ) : NeZero (5 ^ n) := ⟨by positivity⟩

instance five_pow_neZero_rat (n : ℕ) : NeZero (((5 ^ n : ℕ) : ℚ)) := ⟨by positivity⟩

instance cyc_five_pow (n : ℕ) : IsCyclotomicExtension {5 ^ (n + 1)} ℚ (CyclotomicField (5 ^ (n + 1)) ℚ) :=
  CyclotomicField.isCyclotomicExtension (5 ^ (n + 1)) ℚ

/-! ## 1. The order is the icosian tower's -/

theorem two_pow_eq_one_iff_dvd (n K : ℕ) : (2 : ZMod (5 ^ (n + 1))) ^ K = 1 ↔ 5 ^ (n + 1) ∣ 2 ^ K - 1 := by
  have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]

/-- **The order is the icosian tower's**: `5^{n+1} ∣ 2^K − 1 ⟺ 4 · 5ⁿ ∣ K`, from `RH.IcosianTower.two_order`. -/
theorem tower_order_is_icosian (n K : ℕ) : 5 ^ (n + 1) ∣ 2 ^ K - 1 ↔ 4 * 5 ^ n ∣ K := by
  rw [← two_pow_eq_one_iff_dvd, ← two_order n, orderOf_dvd_iff_pow_eq_one]

/-- The two proofs agree: `CycleFiveTower`'s `five_pow_dvd_two_pow_sub_one_iff` at `e = n + 1` and the icosian tower's. -/
theorem tower_orders_agree (n K : ℕ) :
    (5 ^ (n + 1) ∣ 2 ^ K - 1 ↔ 4 * 5 ^ (n + 1 - 1) ∣ K) ∧ (5 ^ (n + 1) ∣ 2 ^ K - 1 ↔ 4 * 5 ^ n ∣ K) :=
  ⟨five_pow_dvd_two_pow_sub_one_iff (by omega), tower_order_is_icosian n K⟩

/-! ## 2. 3 in the tower -/

/-- **3 is a primitive root mod every `5^{n+1}`.** -/
theorem three_order (n : ℕ) : orderOf (3 : ZMod (5 ^ (n + 1))) = 4 * 5 ^ n := by
  obtain ⟨a, ha⟩ := three_is_two_pow (n + 1)
  have h3 := three_eq_two_pow_zmod ha
  have ha5 : (5 : ℤ) ∣ 2 ^ a - 3 ^ 1 := by
    rw [pow_one]; exact dvd_trans (dvd_pow_self 5 (by omega)) ha
  have hmod4 : a % 4 = 3 * 1 % 4 := (five_dvd_gap_iff a 1).1 ha5
  have ha0 : a ≠ 0 := by omega
  have hc4 : Nat.Coprime 4 a := by
    have h2 : Nat.Coprime 2 a := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
    have := Nat.Coprime.pow_left 2 h2
    norm_num at this
    exact this
  have hc5 : Nat.Coprime (5 ^ n) a := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have ha25 : (5 : ℤ) ^ 2 ∣ 2 ^ a - 3 ^ 1 := by
        rw [pow_one]; exact dvd_trans (pow_dvd_pow 5 (by omega)) ha
      have hmod20 : a % 20 = 7 * 1 % 20 := (twentyfive_dvd_gap_iff a 1).1 (by norm_num at ha25 ⊢; exact ha25)
      have : Nat.Coprime 5 a := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 (by omega)
      exact Nat.Coprime.pow_left n this
  have hcop : Nat.Coprime (4 * 5 ^ n) a := Nat.Coprime.mul hc4 hc5
  rw [h3, orderOf_pow' _ ha0, two_order, Nat.Coprime.gcd_eq_one hcop, Nat.div_one]

/-- **3 stays inert up the tower**, as 2 does: no `3^k`, `0 < k < 2 · 5ⁿ`, is `±1` mod `5^{n+1}`. -/
theorem three_inert (n k : ℕ) (hk : 0 < k) (hk' : k < 2 * 5 ^ n) :
    (3 : ZMod (5 ^ (n + 1))) ^ k ≠ 1 ∧ (3 : ZMod (5 ^ (n + 1))) ^ k ≠ -1 := by
  have key : ∀ y : ZMod (5 ^ (n + 1)), y ^ 2 = 1 → (3 : ZMod (5 ^ (n + 1))) ^ k = y → False := by
    intro y hy h
    have h2 : (3 : ZMod (5 ^ (n + 1))) ^ (2 * k) = 1 := by rw [mul_comm, pow_mul, h, hy]
    have := orderOf_dvd_of_pow_eq_one h2
    rw [three_order] at this
    obtain ⟨c, hc⟩ := this
    have : 2 * 5 ^ n ∣ k := ⟨c, Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (by rw [hc]; ring)⟩
    exact absurd (Nat.le_of_dvd hk this) (by omega)
  exact ⟨fun h => key 1 (one_pow _) h, fun h => key (-1) (by ring) h⟩

/-- The base change to layer `n` of a Hecke eigenvalue at 3, where 3 is inert of residue degree `2 · 5ⁿ`. -/
def towerRungThree (lam : ℝ) (n : ℕ) : ℝ := dk lam 3 (2 * 5 ^ n)

/-- Ramanujan's bound at 3 holds at every layer: `λ² ≤ 12 ⟹ (dk λ 3 (2 · 5ⁿ))² ≤ 4 · 3^{2·5ⁿ}`. -/
theorem towerRungThree_sq_le (lam : ℝ) (h : lam ^ 2 ≤ 4 * 3) (n : ℕ) :
    towerRungThree lam n ^ 2 ≤ 4 * 3 ^ (2 * 5 ^ n) :=
  dk_sq_le lam 3 (by norm_num) h _

/-! ## 3. The cycle in the Galois tower -/

theorem cyc_irred (n : ℕ) : Irreducible (cyclotomic (5 ^ (n + 1)) ℚ) := cyclotomic.irreducible_rat (by positivity)

theorem coprime_two_five_pow (n : ℕ) : Nat.Coprime 2 (5 ^ (n + 1)) := Nat.Coprime.pow_right _ (by norm_num)
theorem coprime_three_five_pow (n : ℕ) : Nat.Coprime 3 (5 ^ (n + 1)) := Nat.Coprime.pow_right _ (by norm_num)

/-- **Frobenius at `p` on `ℚ(ζ_{5^{n+1}})`**: the automorphism `autEquivPow` attaches to the unit `p`, `ζ ↦ ζ^p`. -/
def frobAt (n p : ℕ) (hp : Nat.Coprime p (5 ^ (n + 1))) :
    CyclotomicField (5 ^ (n + 1)) ℚ ≃ₐ[ℚ] CyclotomicField (5 ^ (n + 1)) ℚ :=
  (IsCyclotomicExtension.autEquivPow (CyclotomicField (5 ^ (n + 1)) ℚ) (cyc_irred n)).symm (ZMod.unitOfCoprime p hp)

/-- **The gap in the Galois tower**: `σ₂^K = σ₃^m` on `ℚ(ζ_{5^{n+1}})` exactly when `5^{n+1} ∣ 2^K − 3^m`. -/
theorem frob_pow_eq_iff (n K m : ℕ) :
    frobAt n 2 (coprime_two_five_pow n) ^ K = frobAt n 3 (coprime_three_five_pow n) ^ m ↔
      (5 : ℤ) ^ (n + 1) ∣ 2 ^ K - 3 ^ m := by
  set e := IsCyclotomicExtension.autEquivPow (CyclotomicField (5 ^ (n + 1)) ℚ) (cyc_irred n)
  unfold frobAt
  rw [← map_pow, ← map_pow, e.symm.injective.eq_iff, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
  have h := ZMod.intCast_zmod_eq_zero_iff_dvd (2 ^ K - 3 ^ m) (5 ^ (n + 1))
  push_cast at h
  rw [← h, sub_eq_zero]
  push_cast
  rfl

/-- `σ₂` has order `4 · 5ⁿ`: it generates the Galois group, as the icosian tower's `two_order` says. -/
theorem frob_two_order (n : ℕ) : orderOf (frobAt n 2 (coprime_two_five_pow n)) = 4 * 5 ^ n := by
  unfold frobAt
  rw [MulEquiv.orderOf_eq, ← orderOf_units, ZMod.coe_unitOfCoprime]
  push_cast
  exact two_order n

/-- **The gap is the depth**: `σ₂^K = σ₃^m` on `ℚ(ζ_{5^{n+1}})` exactly when `n + 1 ≤ v₅(2^K − 3^m)`, for `2^K ≠ 3^m`. -/
theorem gap_depth (n K m : ℕ) (hne : (2 : ℤ) ^ K - 3 ^ m ≠ 0) :
    frobAt n 2 (coprime_two_five_pow n) ^ K = frobAt n 3 (coprime_three_five_pow n) ^ m ↔
      n + 1 ≤ padicValInt 5 (2 ^ K - 3 ^ m) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [frob_pow_eq_iff, show ((5 : ℤ) ^ (n + 1)) = ((5 : ℕ) : ℤ) ^ (n + 1) by norm_num, padicValInt_dvd_iff]
  simp [hne]

/-! ## 4. The test at every layer -/

/-- **A cycle in the icosian tower**: at every layer `n` there is an `a` with `3 ≡ 2^a mod 5^{n+1}` such that every cycle with
`σ₂^K = σ₃^m` on `ℚ(ζ_{5^{n+1}})` has `K ≡ am mod 4 · 5ⁿ` and `Σ_{odd j} 2^{(j + a(φ − 1) c(j)) mod φ} ≡ 0 mod 5^{n+1}`,
`φ = 4 · 5ⁿ`. -/
theorem cycle_icosian (n : ℕ) :
    ∃ a : ℕ, (5 : ℤ) ^ (n + 1) ∣ 2 ^ a - 3 ∧
      ∀ N K : ℕ, orbit N K = N →
        frobAt n 2 (coprime_two_five_pow n) ^ K = frobAt n 3 (coprime_three_five_pow n) ^ (oddSteps N K).card →
          (4 * 5 ^ n : ℤ) ∣ (K : ℤ) - a * (oddSteps N K).card ∧
            ∑ j ∈ (range K).filter (fun j => natPat N j = true),
              (2 : ZMod (5 ^ (n + 1))) ^ ((j + a * (4 * 5 ^ n - 1) * patOdd (natPat N) j) % (4 * 5 ^ n)) = 0 := by
  obtain ⟨a, ha, h⟩ := cycle_every_five_power (n + 1) (by omega)
  refine ⟨a, ha, fun N K hK hfrob => ?_⟩
  have := h N K hK ((frob_pow_eq_iff n K _).1 hfrob)
  simpa using this

/-- **`1 → 2 → 1` is in no layer**: `σ₂² ≠ σ₃` on every `ℚ(ζ_{5^{n+1}})`, its gap being `1`. -/
theorem trivial_cycle_off_tower (n : ℕ) :
    frobAt n 2 (coprime_two_five_pow n) ^ 2 ≠ frobAt n 3 (coprime_three_five_pow n) ^ 1 := by
  rw [Ne, frob_pow_eq_iff]
  norm_num
  intro h
  have := Int.le_of_dvd (by norm_num) h
  have h5 : (5 : ℤ) ≤ 5 ^ (n + 1) := le_self_pow₀ (by norm_num) (by omega)
  omega

end RH.Collatz
