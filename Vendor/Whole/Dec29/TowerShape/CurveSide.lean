import Vendor.Whole.Dec29.TowerShape.ClassIdentity
import Vendor.Whole.Dec29.WeilES.FourthMoment

/-!
# The curve half of `τ`'s tower: from Deuring over `𝔽_q` and the supersingular traces to the class sums

Tom, 2026-12-29: "Prove TowerShape". Route: `dag/plans/2026-12-29_towershape_route.md`.

Over `K = 𝔽_q`, `q = pⁿ`, let `c(t)` be the number of models `(A, B) ∈ K²`, `4A³ + 27B² ≠ 0`, with trace `t`.

* `towerSumK_eq`: `towerSumK p n k = Σ_{t² ≤ 4q} c(t) h_k(t, q)` (the Hasse bound `RH.FreyStitch.hasse_bound`);
* **`symTrace_ten_split`**: `h₁₀ − 2q⁴h₂ − q³h₄ = t²(t² − q)(t² − 4q)(t² − 2q)²`, which vanishes at every supersingular trace
  for `p ≥ 5`;
* **`curve_side`**: if `c(t) = (q − 1)/2 · H(4q − t²)` for every `t` prime to `p` (Deuring over `𝔽_q`) and every trace
  divisible by `p` that occurs has `t² ∈ {0, q, 4q}`, then, with the weights 4 and 6 over `𝔽_q`
  (`towerSumK_two`, `towerSumK_four`),
  `towerSum p n = (q − 1)/2 · (O^{(10)} − 2q⁴O^{(2)} − q³O^{(4)}) − (q − 1)(2q⁴ + q³)`;
* **`tower_of`**: with `classIdentity`, `towerSum p n = −(q − 1)(1 + τ(pⁿ) − p¹¹τ(pⁿ⁻²))`.
-/

set_option autoImplicit false

noncomputable section

open Finset RH.WeilES RH.LefschetzTau RH.TowerCancellation

namespace RH.TowerShape

variable (p n : ℕ) [hp : Fact p.Prime]

/-- The models over `𝔽_{pⁿ}` with trace `t`. -/
def models (t : ℤ) : Finset (GaloisField p n × GaloisField p n) :=
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  Finset.univ.filter fun ab => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0 ∧ (shortW ab.1 ab.2).traceOfFrobenius = t

/-- The closed Hasse range `t² ≤ 4m`. -/
def hrc (m : ℕ) : Finset ℤ := (Finset.Icc (-(2 * (m : ℤ))) (2 * m)).filter fun t => t ^ 2 ≤ 4 * (m : ℤ)

theorem mem_hrc {m : ℕ} {t : ℤ} : t ∈ hrc m ↔ t ^ 2 ≤ 4 * (m : ℤ) := by
  unfold hrc
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨?_, ?_⟩, h⟩ <;> nlinarith [sq_nonneg (t + 2 * m), sq_nonneg (t - 2 * m), sq_nonneg ((m : ℤ) - 1),
      (Nat.cast_nonneg m : (0 : ℤ) ≤ m)]

/-- **The tower sums by trace**: `towerSumK p n k = Σ_{t² ≤ 4q} c(t) h_k(t, q)`. -/
theorem towerSumK_eq (h5 : 5 ≤ p) (hn : n ≠ 0) (k : ℕ) :
    (towerSumK p n k : ℚ) = ∑ t ∈ hrc (p ^ n), ((models p n t).card : ℚ) * (symTrace k t ((p : ℤ) ^ n) : ℚ) := by
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  have h2 : (2 : GaloisField p n) ≠ 0 := Ring.two_ne_zero (RH.WeilFamily.galoisField_ringChar_ne_two p n h5)
  set N : Finset (GaloisField p n × GaloisField p n) := univ.filter fun ab => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0
    with hN
  set tr : GaloisField p n × GaloisField p n → ℤ := fun ab => (shortW ab.1 ab.2).traceOfFrobenius with htr
  have hsum : towerSumK p n k = ∑ ab ∈ N, symTrace k (tr ab) ((p : ℤ) ^ n) := by
    unfold towerSumK
    rw [← Fintype.sum_prod_type', hN, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ab _ => ?_
    by_cases h : 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 = 0
    · rw [if_pos h, if_neg (not_not.2 h)]
    · rw [if_neg h, if_pos h]
  have hmaps : ∀ ab ∈ N, tr ab ∈ hrc (p ^ n) := by
    intro ab hab
    haveI : (shortW ab.1 ab.2).IsElliptic :=
      RH.RankinPower.isElliptic_shortW h2 ab.1 ab.2 (Finset.mem_filter.1 hab).2
    have hb := RH.FreyStitch.hasse_bound (shortW ab.1 ab.2)
    rw [GaloisField.card p n hn] at hb
    rw [mem_hrc]
    push_cast at hb ⊢
    exact hb
  have hfib : ∑ ab ∈ N, symTrace k (tr ab) ((p : ℤ) ^ n) =
      ∑ t ∈ hrc (p ^ n), ((models p n t).card : ℤ) * symTrace k t ((p : ℤ) ^ n) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl (fun ab hab => by rw [(Finset.mem_filter.1 hab).2]), Finset.sum_const, nsmul_eq_mul]
    congr 2
    unfold models
    rw [hN, Finset.filter_filter]
  rw [hsum, hfib]
  push_cast
  rfl

/-- **The supersingular polynomial**: `h₁₀ − 2q⁴h₂ − q³h₄ = t²(t² − q)(t² − 4q)(t² − 2q)²`. -/
theorem symTrace_ten_split (t q : ℤ) :
    symTrace 10 t q - 2 * q ^ 4 * symTrace 2 t q - q ^ 3 * symTrace 4 t q =
      t ^ 2 * (t ^ 2 - q) * (t ^ 2 - 4 * q) * (t ^ 2 - 2 * q) ^ 2 := by
  simp only [symTrace]
  ring

/-- **The curve half**: from Deuring over `𝔽_q` at the traces prime to `p` and the supersingular traces. -/
theorem curve_side (h5 : 5 ≤ p) (hn : 1 ≤ n)
    (hexact : ∀ t : ℤ, ¬ (p : ℤ) ∣ t → t ^ 2 < 4 * (p : ℤ) ^ n →
      ((models p n t).card : ℚ) = ((p : ℚ) ^ n - 1) / 2 * hurwitzH (4 * ((p ^ n : ℕ) : ℤ) - t ^ 2).toNat)
    (hss : ∀ t : ℤ, (p : ℤ) ∣ t → (models p n t).Nonempty →
      t ^ 2 = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 4 * (p : ℤ) ^ n) :
    (towerSum p n : ℚ) = ((p : ℚ) ^ n - 1) / 2 *
        (ord p n 10 - 2 * ((p : ℚ) ^ n) ^ 4 * ord p n 2 - ((p : ℚ) ^ n) ^ 3 * ord p n 4) -
      ((p : ℚ) ^ n - 1) * (2 * ((p : ℚ) ^ n) ^ 4 + ((p : ℚ) ^ n) ^ 3) := by
  have hn0 : n ≠ 0 := by omega
  set Q : ℤ := (p : ℤ) ^ n with hQ
  have h10 := towerSumK_eq p n h5 hn0 10
  have h2 := towerSumK_eq p n h5 hn0 2
  have h4 := towerSumK_eq p n h5 hn0 4
  have t2 := towerSumK_two p n h5 hn0
  have t4 := towerSumK_four p n h5 hn0
  -- the remainder r(t) = h₁₀ − 2q⁴h₂ − q³h₄
  set r : ℤ → ℚ := fun t => (t ^ 2 * (t ^ 2 - Q) * (t ^ 2 - 4 * Q) * (t ^ 2 - 2 * Q) ^ 2 : ℤ) with hrdef
  have hsplit : (towerSumK p n 10 : ℚ) = 2 * (Q : ℚ) ^ 4 * towerSumK p n 2 + (Q : ℚ) ^ 3 * towerSumK p n 4 +
      ∑ t ∈ hrc (p ^ n), ((models p n t).card : ℚ) * r t := by
    rw [h10, h2, h4, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have e := symTrace_ten_split t Q
    simp only [hrdef]
    have e' : (symTrace 10 t Q : ℚ) = 2 * (Q : ℚ) ^ 4 * symTrace 2 t Q + (Q : ℚ) ^ 3 * symTrace 4 t Q +
        ((t ^ 2 * (t ^ 2 - Q) * (t ^ 2 - 4 * Q) * (t ^ 2 - 2 * Q) ^ 2 : ℤ) : ℚ) := by
      rw [← e]; push_cast; ring
    rw [e']
    ring
  -- only the traces prime to `p` contribute to the remainder
  have hrem : ∑ t ∈ hrc (p ^ n), ((models p n t).card : ℚ) * r t =
      ((p : ℚ) ^ n - 1) / 2 * ∑ t ∈ (hr (p ^ n)).filter (fun t => ¬ (p : ℤ) ∣ t),
        hurwitzH (4 * ((p ^ n : ℕ) : ℤ) - t ^ 2).toNat * r t := by
    rw [← Finset.sum_filter_add_sum_filter_not (hrc (p ^ n)) (fun t => (p : ℤ) ∣ t)]
    have hz : ∑ t ∈ (hrc (p ^ n)).filter (fun t => (p : ℤ) ∣ t), ((models p n t).card : ℚ) * r t = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      obtain ⟨-, hpt⟩ := Finset.mem_filter.1 ht
      rcases (models p n t).eq_empty_or_nonempty with he | hne
      · rw [he, Finset.card_empty, Nat.cast_zero, zero_mul]
      · have hz0 : (t ^ 2 * (t ^ 2 - Q) * (t ^ 2 - 4 * Q) * (t ^ 2 - 2 * Q) ^ 2 : ℤ) = 0 := by
          rcases hss t hpt hne with h | h | h <;> rw [h] <;> ring
        simp only [hrdef, hz0, Int.cast_zero, mul_zero]
    rw [hz, zero_add, Finset.mul_sum]
    have hset : (hrc (p ^ n)).filter (fun t => ¬ (p : ℤ) ∣ t) = (hr (p ^ n)).filter (fun t => ¬ (p : ℤ) ∣ t) := by
      ext t
      simp only [Finset.mem_filter, mem_hrc, mem_hr]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨lt_of_le_of_ne h1 fun heq => h2 ?_, h2⟩
        have : (p : ℤ) ∣ t ^ 2 := by
          rw [heq]; push_cast
          exact Dvd.dvd.mul_left (dvd_pow_self _ hn0) _
        exact Int.Prime.dvd_pow' hp.out this
      · rintro ⟨h1, h2⟩; exact ⟨h1.le, h2⟩
    rw [hset]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    rw [hexact t h2 (by have := mem_hr.1 h1; push_cast at this; exact this)]
    ring
  -- the remainder sum is the combination of the ordinary sums
  have hord : ∑ t ∈ (hr (p ^ n)).filter (fun t => ¬ (p : ℤ) ∣ t), hurwitzH (4 * ((p ^ n : ℕ) : ℤ) - t ^ 2).toNat * r t =
      ord p n 10 - 2 * ((p : ℚ) ^ n) ^ 4 * ord p n 2 - ((p : ℚ) ^ n) ^ 3 * ord p n 4 := by
    unfold ord term
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have e := symTrace_ten_split t Q
    simp only [hrdef]
    have e' : ((t ^ 2 * (t ^ 2 - Q) * (t ^ 2 - 4 * Q) * (t ^ 2 - 2 * Q) ^ 2 : ℤ) : ℚ) =
        (symTrace 10 t Q : ℚ) - 2 * (Q : ℚ) ^ 4 * symTrace 2 t Q - (Q : ℚ) ^ 3 * symTrace 4 t Q := by
      rw [← e]; push_cast; ring
    rw [e', hQ]
    push_cast
    ring
  have hts : (towerSum p n : ℚ) = (towerSumK p n 10 : ℚ) := by rw [towerSumK_ten]
  rw [hts, hsplit, hrem, hord, t2, t4, hQ]
  push_cast
  ring

/-- **The tower at level `pⁿ`**, from the curve half and the class half. -/
theorem tower_of (h5 : 5 ≤ p) (hn : 1 ≤ n) (T : ℕ → ℚ)
    (hES2 : ∀ k, A p k 2 = -lam (p ^ k) 3 + if Even k then 3 * ((p : ℚ) ^ k) / 6 else 0)
    (hES4 : ∀ k, A p k 4 = -lam (p ^ k) 5 + if Even k then 5 * ((p : ℚ) ^ k) ^ 2 / 6 else 0)
    (hτ : ∀ k, T k = -(1 / 2) * A p k 10 - (1 / 2) * lam (p ^ k) 11 +
      if Even k then 11 * ((p : ℚ) ^ k) ^ 5 / 12 else 0)
    (hexact : ∀ t : ℤ, ¬ (p : ℤ) ∣ t → t ^ 2 < 4 * (p : ℤ) ^ n →
      ((models p n t).card : ℚ) = ((p : ℚ) ^ n - 1) / 2 * hurwitzH (4 * ((p ^ n : ℕ) : ℤ) - t ^ 2).toNat)
    (hss : ∀ t : ℤ, (p : ℤ) ∣ t → (models p n t).Nonempty →
      t ^ 2 = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 4 * (p : ℤ) ^ n) :
    (towerSum p n : ℚ) = -((p : ℚ) ^ n - 1) * (1 + (T n - if 2 ≤ n then (p : ℚ) ^ 11 * T (n - 2) else 0)) := by
  rw [curve_side p n h5 hn hexact hss, classIdentity p h5 T hES2 hES4 hτ hn]
  ring

end RH.TowerShape
