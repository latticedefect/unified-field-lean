import Vendor.Whole.Dec29.WeilES.FourthMoment

/-!
# The first floor of the tower: `towerSum p 1` is the tree's list model `lefschetzSum 10 p`

Tom, 2026-12-29: "one on weight-12 Eichler–Shimura from FLT's weight-2 version".

`RH.LefschetzTau` computes in the kernel on a list model of `𝔽_p`: `frobTrace p A B = −Σ_{x < p} (x³ + Ax + B | p)` with
the Legendre symbol by Euler's criterion, and `lefschetzSum k p`. `RH.TowerCancellation.towerSum p n` is defined over
`GaloisField p n`. Here the two are identified at `n = 1`, for every prime `p ≥ 5` and every `k`:

* `quadraticChar_map_ringEquiv`: a ring isomorphism of finite fields carries the quadratic character;
* `legendre_eq_quadraticChar`: the tree's `legendre p r` is `χ(r mod p)` (Euler's criterion, Mathlib's
  `quadraticChar_eq_pow_of_char_ne_two'`);
* `lefschetzSum_eq_zmod`: `lefschetzSum k p` is the sum over `(a, b) ∈ (ZMod p)²` of `h_k(−S(a, b), p)`;
* **`towerSumK_one_eq_lefschetzSum`**: `towerSumK p 1 k = lefschetzSum k p` (`GaloisField.equivZmodP`);
* **`towerSum_one_small`**: the `n = 1` floor of `TowerLefschetz` at `p ∈ {5, 7, 11, 13, 17, 19}`, in `towerSum`'s own
  language, from the kernel's `RH.LefschetzTau.lefschetz_tau`;
* `lefschetzSum_two`, `lefschetzSum_four`, `lefschetzSum_odd`: the entries `k = 1, 2, 3, 4, 5, 7, 9, 11` of the kernel's
  `RH.RankinPower.exact_balance` hold at every prime `p ≥ 5` (from `towerSumK_two`, `towerSumK_four`, `towerSumK_odd`).
-/

set_option autoImplicit false

noncomputable section

open Finset RH.TowerCancellation RH.LefschetzTau

namespace RH.WeilES

/-! ## The quadratic character under ring isomorphisms, and Euler's criterion -/

theorem quadraticChar_map_ringEquiv {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
    [DecidableEq K] (e : F ≃+* K) (y : F) : quadraticChar K (e y) = quadraticChar F y := by
  simp only [quadraticChar_apply, quadraticCharFun]
  have h0 : e y = 0 ↔ y = 0 := map_eq_zero_iff e e.injective
  have hs : IsSquare (e y) ↔ IsSquare y :=
    ⟨fun ⟨r, hr⟩ => ⟨e.symm r, by rw [← map_mul, ← hr, e.symm_apply_apply]⟩, fun ⟨r, hr⟩ => ⟨e r, by rw [hr, map_mul]⟩⟩
  by_cases hy : y = 0
  · rw [if_pos (h0.2 hy), if_pos hy]
  · rw [if_neg (fun h => hy (h0.1 h)), if_neg hy]
    by_cases hsq : IsSquare y
    · rw [if_pos (hs.2 hsq), if_pos hsq]
    · rw [if_neg (fun h => hsq (hs.1 h)), if_neg hsq]

/-- **Euler's criterion for the tree's `legendre`**: `legendre p r = χ(r mod p)` for an odd prime `p`. -/
theorem legendre_eq_quadraticChar (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (r : ℕ) :
    legendre p r = quadraticChar (ZMod p) (r : ZMod p) := by
  unfold legendre
  have hcast : ((r % p : ℕ) : ZMod p) = (r : ZMod p) := ZMod.natCast_mod r p
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  by_cases h0 : r % p = 0
  · rw [if_pos h0]
    have : (r : ZMod p) = 0 := by rw [← hcast, h0, Nat.cast_zero]
    rw [this, quadraticChar_zero]
  · rw [if_neg h0]
    have hne : (r : ZMod p) ≠ 0 := by
      rw [← hcast]
      intro h
      rw [ZMod.natCast_eq_zero_iff] at h
      exact h0 (Nat.eq_zero_of_dvd_of_lt h (Nat.mod_lt _ hp.out.pos))
    have hpow := quadraticChar_eq_pow_of_char_ne_two' hF (r : ZMod p)
    rw [ZMod.card] at hpow
    have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.out.odd_of_ne_two hp2)
    have hp2' : p / 2 = (p - 1) / 2 := by omega
    have hv : (((r % p) ^ ((p - 1) / 2) % p : ℕ) : ZMod p) = (r : ZMod p) ^ ((p - 1) / 2) := by
      rw [ZMod.natCast_mod, Nat.cast_pow, hcast]
    have hvlt : (r % p) ^ ((p - 1) / 2) % p < p := Nat.mod_lt _ hp.out.pos
    have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hF
    rcases quadraticChar_dichotomy hne with h1 | h1
    · rw [h1, if_pos]
      have hc : (((r % p) ^ ((p - 1) / 2) % p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        rw [hv, ← hp2', ← hpow, h1]; simp
      have := congrArg ZMod.val hc
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hvlt,
        Nat.mod_eq_of_lt hp.out.one_lt] at this
    · rw [h1, if_neg]
      intro hv1
      have hc : (r : ZMod p) ^ ((p - 1) / 2) = 1 := by rw [← hv, hv1, Nat.cast_one]
      rw [← hp2', ← hpow, h1] at hc
      apply h2
      have : ((-1 : ℤ) : ZMod p) = -1 := by simp
      rw [this] at hc
      linear_combination -hc

/-! ## List sums and sums over `ZMod p` -/

theorem list_sum_range (n : ℕ) (f : ℕ → ℤ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem sum_zmod_val (p : ℕ) [NeZero p] (f : ℕ → ℤ) : ∑ a : ZMod p, f a.val = ∑ i ∈ Finset.range p, f i := by
  refine Finset.sum_nbij' (fun a => a.val) (fun i => (i : ZMod p)) (fun a _ => Finset.mem_range.2 (ZMod.val_lt a))
    (fun _ _ => Finset.mem_univ _) (fun a _ => ZMod.natCast_zmod_val a) (fun i hi => ?_) (fun _ _ => rfl)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hi)]

/-- `charSum` over `ZMod p`. -/
theorem frobTrace_eq (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (a b : ZMod p) :
    frobTrace p a.val b.val = -charSum a b := by
  unfold frobTrace charSum
  rw [list_sum_range, ← sum_zmod_val p]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [legendre_eq_quadraticChar p hp2]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- **`lefschetzSum` over `ZMod p`**: the sum over `(a, b) ∈ (ZMod p)²`, `4a³ + 27b² ≠ 0`, of `h_k(−S(a, b), p)`. -/
theorem lefschetzSum_eq_zmod (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) :
    lefschetzSum k p = ∑ a : ZMod p, ∑ b : ZMod p,
      (if 4 * a ^ 3 + 27 * b ^ 2 = 0 then 0 else symTrace k (-charSum a b) (p : ℤ)) := by
  unfold lefschetzSum
  rw [list_sum_range, ← sum_zmod_val p]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [list_sum_range, ← sum_zmod_val p]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hc : ((4 * a.val ^ 3 + 27 * b.val ^ 2 : ℕ) : ZMod p) = 4 * a ^ 3 + 27 * b ^ 2 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hiff : (4 * a.val ^ 3 + 27 * b.val ^ 2) % p = 0 ↔ 4 * a ^ 3 + 27 * b ^ 2 = 0 := by
    rw [← hc, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  by_cases h : 4 * a ^ 3 + 27 * b ^ 2 = 0
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h, frobTrace_eq p hp2]

/-! ## `towerSumK p 1 = lefschetzSum` -/

/-- **The first floor**: `towerSumK p 1 k = lefschetzSum k p` for every prime `p ≥ 5` and every `k`. -/
theorem towerSumK_one_eq_lefschetzSum (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (k : ℕ) :
    towerSumK p 1 k = lefschetzSum k p := by
  have hp2 : p ≠ 2 := by omega
  rw [lefschetzSum_eq_zmod p hp2 k]
  letI : Fintype (GaloisField p 1) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p 1) := Classical.decEq _
  have hF : ringChar (GaloisField p 1) ≠ 2 := RH.WeilFamily.galoisField_ringChar_ne_two p 1 h5
  let e : GaloisField p 1 ≃+* ZMod p := (GaloisField.equivZmodP p).toRingEquiv
  unfold towerSumK
  rw [sum_symTrace_eq_charSum hF, pow_one]
  rw [← Fintype.sum_equiv e.symm.toEquiv (fun a => ∑ B : GaloisField p 1,
    (if 4 * e.symm a ^ 3 + 27 * B ^ 2 = 0 then 0 else symTrace k (-charSum (e.symm a) B) (p : ℤ))) _
    (fun a => rfl)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Fintype.sum_equiv e.symm.toEquiv (fun b =>
    (if 4 * e.symm a ^ 3 + 27 * e.symm b ^ 2 = 0 then 0 else symTrace k (-charSum (e.symm a) (e.symm b)) (p : ℤ))) _
    (fun b => rfl)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hΔ : 4 * e.symm a ^ 3 + 27 * e.symm b ^ 2 = e.symm (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]
  have hS : charSum (e.symm a) (e.symm b) = charSum a b := by
    unfold charSum
    rw [← Fintype.sum_equiv e.symm.toEquiv (fun y => quadraticChar (GaloisField p 1)
      (e.symm y ^ 3 + e.symm a * e.symm y + e.symm b)) _ (fun y => rfl)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show e.symm y ^ 3 + e.symm a * e.symm y + e.symm b = e.symm (y ^ 3 + a * y + b) by
      simp only [map_add, map_mul, map_pow], quadraticChar_map_ringEquiv]
  rw [hΔ, hS]
  by_cases h : 4 * a ^ 3 + 27 * b ^ 2 = 0
  · rw [if_pos (by rw [h, map_zero]), if_pos h]
  · rw [if_neg (fun h' => h ((map_eq_zero_iff e.symm e.symm.injective).1 h')), if_neg h]

/-- `towerSum p 1 = lefschetzSum 10 p`. -/
theorem towerSum_one_eq_lefschetzSum (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) : towerSum p 1 = lefschetzSum 10 p :=
  towerSumK_one_eq_lefschetzSum p h5 10

/-- **The `n = 1` floor of `TowerLefschetz` at `p ∈ {5, 7, 11, 13, 17, 19}`**: `towerSum p 1 = (p − 1)(−1 − τ(p))`. -/
theorem towerSum_one_small (p : ℕ) [Fact p.Prime] (hp : p ∈ [5, 7, 11, 13, 17, 19]) :
    towerSum p 1 = ((p : ℤ) - 1) * (-1 - RH.Rank16Holonomy.tau p) := by
  have h5 : 5 ≤ p := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; omega
  rw [towerSum_one_eq_lefschetzSum p h5]
  exact lefschetz_tau p hp

/-- `exact_balance` at `k = 2` holds at every prime `p ≥ 5`. -/
theorem lefschetzSum_two (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) : lefschetzSum 2 p = -((p : ℤ) - 1) := by
  rw [← towerSumK_one_eq_lefschetzSum p h5, towerSumK_two p 1 h5 one_ne_zero, pow_one]

/-- `exact_balance` at `k = 4` holds at every prime `p ≥ 5`. -/
theorem lefschetzSum_four (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) : lefschetzSum 4 p = -((p : ℤ) - 1) := by
  rw [← towerSumK_one_eq_lefschetzSum p h5, towerSumK_four p 1 h5 one_ne_zero, pow_one]

/-- `exact_balance` at every odd `k` holds at every prime `p ≥ 5`. -/
theorem lefschetzSum_odd (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) {k : ℕ} (hk : Odd k) : lefschetzSum k p = 0 := by
  rw [← towerSumK_one_eq_lefschetzSum p h5, towerSumK_odd p 1 h5 hk]

end RH.WeilES
