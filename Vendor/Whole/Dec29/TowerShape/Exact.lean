import Vendor.Whole.Dec29.TowerShape.CurveSide

/-!
# Deuring over `𝔽_q` is exact, by counting

Tom, 2026-12-29: "Prove TowerShape". Route: `dag/plans/2026-12-29_towershape_route.md`, step 3.

The lifting argument gives the upper bound `c(t) ≤ (q − 1)/2 · H(4q − t²)` for the traces `t` prime to `p`. The models
number `q² − q` (`towerSumK_zero`), so the bound is an equality as soon as the class numbers of the ordinary traces and the
supersingular models add up to `q² − q`:

* `ord_zero_even`, `ord_zero_odd`: with Kronecker–Hurwitz at the levels `pᵏ` (`hKH`), the ordinary class sum
  `O^{(0)}_k = Σ_{p ∤ t} H(4q − t²)` is `2q − 2d_p` for `k` even and `2q − H(4p)` for `k` odd, where
  `d_p = (p − 1)/12 + (1 − (−4/p))/4 + (1 − (−3/p))/3` is the number of supersingular `j` (Eichler–Deuring);
* **`exact_of_mass`**: if the supersingular models are at most `(q − 1)·M` and `O^{(0)} = 2q − 2M`, every ordinary
  count is Deuring's and the supersingular models are exactly `(q − 1)·M`;
* **`ss_trace_zero_odd`**: for `n` odd, with Eichler–Selberg in weight 4 at the levels `pᵏ`, every supersingular trace that
  occurs is `0` (the weight-4 count `towerSumK_two` leaves no room).
-/

set_option autoImplicit false

noncomputable section

open Finset RH.WeilES RH.LefschetzTau RH.TowerCancellation

namespace RH.TowerShape

variable (p : ℕ) [hp : Fact p.Prime]

/-! ## The defect at every level -/

theorem D_iter (h5 : 5 ≤ p) (w : ℕ) {k : ℕ} (hk : 1 ≤ k) : ∀ j, D p (k + 2 * j) w = (p : ℚ) ^ (w * j) * D p k w
  | 0 => by simp
  | j + 1 => by
    rw [show k + 2 * (j + 1) = (k + 2 * j) + 2 by ring, D_step p h5 w (by omega), D_iter h5 w hk j]
    ring

theorem D_one (h5 : 5 ≤ p) (w : ℕ) : D p 1 w = -term (p ^ 1) w 0 := by
  simp only [D, Bk, show ¬ (2 : ℕ) ≤ 1 by norm_num, if_false, sub_zero]
  rw [split_one p h5 w]
  ring

theorem D_two (h5 : 5 ≤ p) (w : ℕ) :
    D p 2 w = (p : ℚ) ^ w * ∑ s ∈ hr (p ^ 0), (chiN p 0 s - 1) * term (p ^ 0) w s := by
  simp only [D, Bk, show (2 : ℕ) ≤ 2 by norm_num, if_true, show 2 - 2 = 0 by norm_num]
  rw [rec_two p h5 w, A, wcs_eq]
  simp only [sub_mul, Finset.sum_sub_distrib, one_mul]
  ring

/-! ## The ordinary class sums in weight 0 -/

/-- The divisor sum `σ(m)`. -/
def sig (m : ℕ) : ℚ := ∑ d ∈ m.divisors, (d : ℚ)

theorem sig_pow (k : ℕ) : sig (p ^ k) = ∑ i ∈ Finset.range (k + 1), (p : ℚ) ^ i := by
  unfold sig
  rw [Nat.divisors_prime_pow hp.out k, Finset.sum_map]
  simp

theorem sig_succ_succ (k : ℕ) : sig (p ^ (k + 2)) = (p : ℚ) * sig (p ^ k) + 1 + (p : ℚ) ^ (k + 2) := by
  rw [sig_pow, sig_pow, Finset.sum_range_succ, Finset.sum_range_succ', Finset.mul_sum, pow_zero]
  have : ∀ i ∈ Finset.range (k + 1), (p : ℚ) ^ (i + 1) = (p : ℚ) * (p : ℚ) ^ i := fun i _ => by ring
  rw [Finset.sum_congr rfl this]
  try ring

/-- `d_p`, the number of supersingular `j`: `(p − 1)/12 + (1 − (−4/p))/4 + (1 − (−3/p))/3`. -/
def dp : ℚ := ((p : ℚ) - 1) / 12 + (1 - (legendreSym p (-4) : ℚ)) / 4 + (1 - (legendreSym p (-3) : ℚ)) / 3

theorem hurwitzH_four : hurwitzH 4 = 1 / 2 := by
  unfold hurwitzH; rw [show RH.Gross23.hurwitz12 4 = 6 by decide +kernel]; norm_num

theorem hurwitzH_three : hurwitzH 3 = 1 / 3 := by
  unfold hurwitzH; rw [show RH.Gross23.hurwitz12 3 = 4 by decide +kernel]; norm_num

theorem D_two_zero (h5 : 5 ≤ p) : D p 2 0 = ((legendreSym p (-4) : ℚ) - 1) / 2 + 2 * ((legendreSym p (-3) : ℚ) - 1) / 3 := by
  rw [D_two p h5 0, hr_one p, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [chiN, term, pow_zero, Nat.cast_one, symTrace]
  norm_num [hurwitzH_four, hurwitzH_three, show Int.toNat 3 = 3 from rfl, show Int.toNat 4 = 4 from rfl]
  ring

theorem ord_eq (k w : ℕ) : ord p k w = Bk p k w + D p k w := by unfold D; ring

theorem ord_zero_even (h5 : 5 ≤ p)
    (hKH : ∀ k, A p k 0 = 2 * sig (p ^ k) - lam (p ^ k) 1 + if Even k then 1 / 6 else 0)
    {k : ℕ} (hk : 2 ≤ k) (he : Even k) : ord p k 0 = 2 * (p : ℚ) ^ k - 2 * dp p := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 + 2 * j := ⟨(k - 2) / 2, by obtain ⟨m, hm⟩ := he; omega⟩
  rw [ord_eq, D_iter p h5 0 (by norm_num) j, zero_mul, pow_zero, one_mul, D_two_zero p h5]
  simp only [Bk, show (2 : ℕ) ≤ 2 + 2 * j by omega, if_true, show 2 + 2 * j - 2 = 2 * j by omega]
  rw [hKH, hKH, show 2 + 2 * j = 2 * j + 2 by ring, sig_succ_succ, lam_succ_succ]
  have h1 : Even (2 * j + 2) := ⟨j + 1, by ring⟩
  have h2 : Even (2 * j) := ⟨j, by ring⟩
  simp only [h1, h2, if_true, dp]
  ring

theorem toNat_four_p : (4 * ((p ^ 1 : ℕ) : ℤ) - 0 ^ 2).toNat = 4 * p := by
  rw [show (4 * ((p ^ 1 : ℕ) : ℤ) - 0 ^ 2) = ((4 * p : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]

theorem ord_zero_odd (h5 : 5 ≤ p)
    (hKH : ∀ k, A p k 0 = 2 * sig (p ^ k) - lam (p ^ k) 1 + if Even k then 1 / 6 else 0)
    {k : ℕ} (ho : Odd k) : ord p k 0 = 2 * (p : ℚ) ^ k - hurwitzH (4 * p) := by
  obtain ⟨j, rfl⟩ := ho
  rw [ord_eq, show 2 * j + 1 = 1 + 2 * j by ring, D_iter p h5 0 (by norm_num) j, zero_mul, pow_zero, one_mul,
    D_one p h5 0]
  simp only [term, symTrace, Int.cast_one, one_mul]
  rw [toNat_four_p]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [Bk, show ¬ (2 : ℕ) ≤ 1 + 2 * 0 by norm_num, if_false, sub_zero, mul_zero, add_zero]
    rw [hKH, lam_one, sig_pow, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [show ¬ Even (1 + 2 * 0) by decide, if_false, add_zero]
    push_cast
    ring
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [Bk, show (2 : ℕ) ≤ 1 + 2 * (i + 1) by omega, if_true, show 1 + 2 * (i + 1) - 2 = 1 + 2 * i by omega]
    rw [hKH, hKH, show 1 + 2 * (i + 1) = (1 + 2 * i) + 2 by ring, sig_succ_succ, lam_succ_succ]
    have h1 : ¬ Even (1 + 2 * i + 2) := by rw [Nat.even_add_one.not, not_not] <;> simp [Nat.even_add]
    have h2 : ¬ Even (1 + 2 * i) := by simp [Nat.even_add]
    simp only [h1, h2, if_false, add_zero]
    push_cast
    ring

/-! ## The counting -/

variable (n : ℕ)

/-- **Deuring over `𝔽_q` is exact, by counting.** If every ordinary count is at most Deuring's, the supersingular models
are at most `(q − 1)·M`, and the ordinary class sum is `2q − 2M`, then every ordinary count is Deuring's. -/
theorem exact_of_mass (h5 : 5 ≤ p) (hn : 1 ≤ n) (M : ℚ)
    (hU : ∀ t : ℤ, ¬ (p : ℤ) ∣ t → t ^ 2 < 4 * (p : ℤ) ^ n →
      ((models p n t).card : ℚ) ≤ ((p : ℚ) ^ n - 1) / 2 * hurwitzH (4 * ((p ^ n : ℕ) : ℤ) - t ^ 2).toNat)
    (hM : ∑ t ∈ (hrc (p ^ n)).filter (fun t => (p : ℤ) ∣ t), ((models p n t).card : ℚ) ≤ ((p : ℚ) ^ n - 1) * M)
    (hO : ord p n 0 = 2 * (p : ℚ) ^ n - 2 * M) :
    ∀ t : ℤ, ¬ (p : ℤ) ∣ t → t ^ 2 < 4 * (p : ℤ) ^ n →
      ((models p n t).card : ℚ) = ((p : ℚ) ^ n - 1) / 2 * hurwitzH (4 * ((p ^ n : ℕ) : ℤ) - t ^ 2).toNat := by
  have hn0 : n ≠ 0 := by omega
  have hq1 : (1 : ℚ) < (p : ℚ) ^ n := one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) hn0
  -- the total
  have htot := towerSumK_eq p n h5 hn0 0
  rw [towerSumK_zero p n h5 hn0] at htot
  simp only [symTrace, Int.cast_one, mul_one] at htot
  rw [← Finset.sum_filter_add_sum_filter_not (hrc (p ^ n)) (fun t => (p : ℤ) ∣ t)] at htot
  -- the ordinary traces of `hrc` are those of `hr`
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
  rw [hset] at htot
  set U : ℤ → ℚ := fun t => ((p : ℚ) ^ n - 1) / 2 * hurwitzH (4 * ((p ^ n : ℕ) : ℤ) - t ^ 2).toNat with hUdef
  have hsumU : ∑ t ∈ (hr (p ^ n)).filter (fun t => ¬ (p : ℤ) ∣ t), U t = ((p : ℚ) ^ n - 1) / 2 * ord p n 0 := by
    rw [ord, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hUdef, term, symTrace, Int.cast_one, one_mul]
  have hgap : ∑ t ∈ (hr (p ^ n)).filter (fun t => ¬ (p : ℤ) ∣ t), (U t - (models p n t).card) = 0 := by
    have hle : ∑ t ∈ (hr (p ^ n)).filter (fun t => ¬ (p : ℤ) ∣ t), (U t - (models p n t).card) ≤ 0 := by
      rw [Finset.sum_sub_distrib, hsumU, hO]
      push_cast at htot
      nlinarith [hM, htot]
    have hge : 0 ≤ ∑ t ∈ (hr (p ^ n)).filter (fun t => ¬ (p : ℤ) ∣ t), (U t - (models p n t).card) := by
      refine Finset.sum_nonneg fun t ht => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
      have := hU t h2 (by have := mem_hr.1 h1; push_cast at this; exact this)
      simp only [hUdef]; linarith
    linarith
  intro t ht htq
  have hmem : t ∈ (hr (p ^ n)).filter (fun t => ¬ (p : ℤ) ∣ t) :=
    Finset.mem_filter.2 ⟨mem_hr.2 (by push_cast; exact htq), ht⟩
  have hnn : ∀ s ∈ (hr (p ^ n)).filter (fun t => ¬ (p : ℤ) ∣ t), 0 ≤ U s - (models p n s).card := by
    intro s hs
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
    have := hU s h2 (by have := mem_hr.1 h1; push_cast at this; exact this)
    simp only [hUdef]; linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hgap t hmem
  simp only [hUdef] at this
  linarith

/-- **For `n` odd every supersingular trace that occurs is `0`.** With Deuring over `𝔽_q` at the ordinary traces, the
weight-4 count `towerSumK_two` and Eichler–Selberg in weight 4 at the levels `pᵏ` leave no room for `t ≠ 0`. -/
theorem ss_trace_zero_odd (h5 : 5 ≤ p) (ho : Odd n)
    (hKH : ∀ k, A p k 0 = 2 * sig (p ^ k) - lam (p ^ k) 1 + if Even k then 1 / 6 else 0)
    (hES2 : ∀ k, A p k 2 = -lam (p ^ k) 3 + if Even k then 3 * ((p : ℚ) ^ k) / 6 else 0)
    (hexact : ∀ t : ℤ, ¬ (p : ℤ) ∣ t → t ^ 2 < 4 * (p : ℤ) ^ n →
      ((models p n t).card : ℚ) = ((p : ℚ) ^ n - 1) / 2 * hurwitzH (4 * ((p ^ n : ℕ) : ℤ) - t ^ 2).toNat) :
    ∀ t : ℤ, (p : ℤ) ∣ t → (models p n t).Nonempty → t ^ 2 = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 4 * (p : ℤ) ^ n := by
  have hn : 1 ≤ n := by obtain ⟨j, rfl⟩ := ho; omega
  have hn0 : n ≠ 0 := by omega
  -- weights 0 and 2 over `𝔽_q`, by trace
  have h0 := towerSumK_eq p n h5 hn0 0
  have h2 := towerSumK_eq p n h5 hn0 2
  rw [towerSumK_zero p n h5 hn0] at h0
  rw [towerSumK_two p n h5 hn0] at h2
  -- so `Σ c(t) t² = (q − 1)(q² − 1)`
  have hsq : ∑ t ∈ hrc (p ^ n), ((models p n t).card : ℚ) * ((t : ℚ) ^ 2) =
      ((p : ℚ) ^ n - 1) * (((p : ℚ) ^ n) ^ 2 - 1) := by
    have e : ∀ t ∈ hrc (p ^ n), ((models p n t).card : ℚ) * ((t : ℚ) ^ 2) =
        ((models p n t).card : ℚ) * (symTrace 2 t ((p : ℤ) ^ n) : ℚ) +
          (p : ℚ) ^ n * (((models p n t).card : ℚ) * (symTrace 0 t ((p : ℤ) ^ n) : ℚ)) := by
      intro t _; simp only [symTrace]; push_cast; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← h2, ← h0]
    push_cast; ring
  -- the ordinary part of it
  have hO0 := ord_zero_odd p h5 hKH ho
  have hO2 : ord p n 2 = -2 + (p : ℚ) ^ n * hurwitzH (4 * p) := by
    obtain ⟨j, rfl⟩ := ho
    rw [ord_eq, show 2 * j + 1 = 1 + 2 * j by ring, D_iter p h5 2 (by norm_num) j, D_one p h5 2]
    simp only [term, show symTrace 2 0 ((p ^ 1 : ℕ) : ℤ) = -(p : ℤ) by simp [symTrace]]
    rw [toNat_four_p]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [Bk, show ¬ (2 : ℕ) ≤ 1 + 2 * 0 by norm_num, if_false, sub_zero]
      rw [hES2, show 1 + 2 * 0 = 1 by rfl]
      simp only [show ¬ Even 1 by decide, if_false, add_zero, lam_one]
      push_cast; ring_nf
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp only [Bk, show (2 : ℕ) ≤ 1 + 2 * (i + 1) by omega, if_true, show 1 + 2 * (i + 1) - 2 = 1 + 2 * i by omega]
      rw [hES2, hES2, show 1 + 2 * (i + 1) = (1 + 2 * i) + 2 by ring, lam_succ_succ]
      have h1 : ¬ Even (1 + 2 * i + 2) := by simp [Nat.even_add]
      have h2 : ¬ Even (1 + 2 * i) := by simp [Nat.even_add]
      simp only [h1, h2, if_false, add_zero]
      push_cast; ring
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
  have hord : ∑ t ∈ (hrc (p ^ n)).filter (fun t => ¬ (p : ℤ) ∣ t), ((models p n t).card : ℚ) * ((t : ℚ) ^ 2) =
      ((p : ℚ) ^ n - 1) * (((p : ℚ) ^ n) ^ 2 - 1) := by
    rw [hset]
    have e : ∀ t ∈ (hr (p ^ n)).filter (fun t => ¬ (p : ℤ) ∣ t), ((models p n t).card : ℚ) * ((t : ℚ) ^ 2) =
        ((p : ℚ) ^ n - 1) / 2 * (term (p ^ n) 2 t + (p : ℚ) ^ n * term (p ^ n) 0 t) := by
      intro t ht
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
      rw [hexact t h2 (by have := mem_hr.1 h1; push_cast at this; exact this)]
      simp only [term, symTrace]; push_cast; ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    change ((p : ℚ) ^ n - 1) / 2 * (ord p n 2 + (p : ℚ) ^ n * ord p n 0) = _
    rw [hO2, hO0]
    ring
  -- so the supersingular traces carry `Σ c(t) t² = 0`
  rw [← Finset.sum_filter_add_sum_filter_not (hrc (p ^ n)) (fun t => (p : ℤ) ∣ t), hord] at hsq
  have hzero : ∑ t ∈ (hrc (p ^ n)).filter (fun t => (p : ℤ) ∣ t), ((models p n t).card : ℚ) * ((t : ℚ) ^ 2) = 0 := by
    linarith
  intro t ht hne
  left
  have hmem : t ∈ (hrc (p ^ n)).filter (fun t => (p : ℤ) ∣ t) := by
    refine Finset.mem_filter.2 ⟨?_, ht⟩
    obtain ⟨ab, hab⟩ := hne
    letI : Fintype (GaloisField p n) := Fintype.ofFinite _
    letI : DecidableEq (GaloisField p n) := Classical.decEq _
    have h2' : (2 : GaloisField p n) ≠ 0 := Ring.two_ne_zero (RH.WeilFamily.galoisField_ringChar_ne_two p n h5)
    unfold models at hab
    obtain ⟨-, hΔ, htr⟩ := Finset.mem_filter.1 hab
    haveI : (shortW ab.1 ab.2).IsElliptic := RH.RankinPower.isElliptic_shortW h2' ab.1 ab.2 hΔ
    have hb := RH.FreyStitch.hasse_bound (shortW ab.1 ab.2)
    rw [GaloisField.card p n hn0, htr] at hb
    rw [mem_hrc]; push_cast at hb ⊢; exact hb
  have hnn : ∀ s ∈ (hrc (p ^ n)).filter (fun t => (p : ℤ) ∣ t), 0 ≤ ((models p n s).card : ℚ) * ((s : ℚ) ^ 2) :=
    fun s _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have h := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hzero t hmem
  have hc : ((models p n t).card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hne).ne'
  have : (t : ℚ) ^ 2 = 0 := by
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hc
    · exact h
  exact_mod_cast this

end RH.TowerShape
