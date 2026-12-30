import Vendor.Whole.Dec30.GoldenLadder.InertTwo

/-!
# Rung 9 of the golden ladder, with the inert 2

The ninth rung is shell `F(18) = 2584` of `E₈` in the golden window, and its Lucas number is `L₉ = 76 = 4 · 19`: the inert prime 2,
twice, and the split prime 19. Its count is `120 · 21 · 20² = 1,008,000` points.

**What the tree had**, used here by name: the steps above a split prime and their division (`cover`, `assoc_or_coprime`, `GPrime`,
`GPrime.bar`, `cancel_gold`, `PrimeCount.lean`, `EverySplit.lean`), the count at every split prime (`count_split`), the counts at
2 and 4 (`count_two`, `count_four`, `InertTwo.lean`), and the rung counts (`rung_count_odd`, `Lengths.lean`).

* `right_unique`: if `y b = y' b'` with `b`, `b'` of norm `q` and `q` not dividing `nrd y`, then `b' = c b` for a unit `c`.
* **`count_mul`**: for `m` prime to a split prime `p`, `#T(m p) · 120 = #T(m) · #T(p)`: every icosian of norm `m p` is one of norm
  `m` times one of norm `p`, in one way up to the 120 units.
* **`split_two`**, **`split_four`**: `600 (p + 1)²` and `2520 (p + 1)²` icosians of squared length `2p` and `4p`, for every prime
  `p ≡ ±1 (mod 5)`; `norm_two_ncard`, `norm_four_ncard`: `600` and `2520` of squared length 2 and 4.
* **`rung_three`**: the third rung, shell `F(6) = 8`, `L₃ = 4`: `120 · 21` points. **`rung_four_prime`**: every odd rung with
  `L_m = 4p`, `p` prime: `120 · 21 · (p + 1)²`. **`rung_nine`**: `120 · 21 · 20²`.

**What it teaches.** The count is multiplicative, prime by prime, because the primes of `ℤ[φ]` above different rational primes are
apart: a right factor above one prime is unique up to a unit when the rest of the norm is prime to it. The local factors are
`(p + 1)²` at a split prime, the two projective lines over `𝔽_p`, and `1 + 4 + 16 = 21` at `4 = 2²`, the paths of length at most two
from a vertex of the 5-regular tree at the inert 2 that do not turn back, counted with the one that does. At rung 9 the two meet.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GoldenLadder

open GoldenIcosian RH.Connect.H4Fold RH.SeedShell Real

local notation "φ" => goldenRatio

attribute [-instance] Classical.decEq Classical.propDecidable

variable {p : ℕ} [hp : Fact p.Prime]

/-- **A right factor above `q` is unique up to a unit** when `q` does not divide the rest of the norm. -/
theorem right_unique (P : GPrime p) {y y' b b' : IR} (hb : nrdZ b = P.q) (hb' : nrdZ b' = P.q)
    (h : y * b = y' * b') (hy : rdp P.r (nrdZ y) ≠ 0) : ∃ c : IR, nrdZ c = (1, 0) ∧ b' = c * b := by
  rcases assoc_or_coprime P hb hb' with h1 | ⟨α, β, h1⟩
  · exact h1
  · exfalso
    have e1 : b * hstar (y * b) = scl P.q * hstar y := by rw [hstar_mul, ← mul_assoc, self_mul_hstar, hb]
    have e2 : b' * hstar (y * b) = scl P.q * hstar y' := by rw [h, hstar_mul, ← mul_assoc, self_mul_hstar, hb']
    have hsx : hstar (y * b) = scl P.q * (α * hstar y + β * hstar y') := by
      calc hstar (y * b) = (α * b + β * b') * hstar (y * b) := by rw [← h1, one_mul]
        _ = α * (b * hstar (y * b)) + β * (b' * hstar (y * b)) := by noncomm_ring
        _ = _ := by rw [e1, e2, scl_central, scl_central, mul_add]
    have hxW : y * b = hstar (α * hstar y + β * hstar y') * scl P.q := by
      rw [← hstar_hstar (y * b), hsx, hstar_mul, hstar_scl]
    have hn := congrArg nrdZ hxW
    rw [nrdZ_mul, nrdZ_mul, nrdZ_scl, hb, ← cm_assoc] at hn
    have hy' := cancel_gold P.hpos hn
    apply hy
    rw [hy', rdp_cm P.hr, P.hq0, mul_zero]

theorem rdp_nat (r : ZMod p) (m : ℕ) : rdp r ((m : ℤ), 0) = (m : ZMod p) := by simp [rdp]

/-- **The count is multiplicative across a split prime.** -/
theorem count_mul (P : GPrime p) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (m : ℕ) (hm : (m : ZMod p) ≠ 0) :
    (Tn ((m : ℤ) * p, 0)).card * 120 = (Tn ((m : ℤ), 0)).card * (Tn ((p : ℤ), 0)).card := by
  classical
  set Q := P.bar with hQ
  have hpq : cm P.q Q.q = ((p : ℤ), 0) := by rw [hQ]; show cm P.q (conjZ P.q) = _; rw [cm_conjZ, P.hq]
  have hqp : cm Q.q P.q = ((p : ℤ), 0) := by rw [cm_comm, hpq]
  have hmp : ((m : ℤ) * p, (0 : ℤ)) = cm ((m : ℤ), 0) ((p : ℤ), 0) := by simp [cm]
  have hapart : rdp P.r Q.q ≠ 0 := by
    rw [hQ]; show rdp P.r (conjZ P.q) ≠ 0
    have := rdp_conjZ (1 - P.r) P.q
    rw [sub_sub_cancel] at this
    rw [this]; exact P.other hp5
  have hmaps : ∀ zw ∈ Tn ((m : ℤ), 0) ×ˢ Tn ((p : ℤ), 0), zw.1 * zw.2 ∈ Tn ((m : ℤ) * p, 0) := by
    intro zw hzw
    rw [Finset.mem_product, mem_Tn, mem_Tn] at hzw
    rw [mem_Tn, nrdZ_mul, hzw.1, hzw.2, hmp]
  have hfib : ∀ x ∈ Tn ((m : ℤ) * p, 0),
      ((Tn ((m : ℤ), 0) ×ˢ Tn ((p : ℤ), 0)).filter (fun zw : IR × IR => zw.1 * zw.2 = x)).card = 120 := by
    intro x hx
    have hxn := mem_Tn.1 hx
    have hrx : rdp P.r (nrdZ x) = 0 := by rw [hxn]; simp [rdp]
    obtain ⟨y₁, b₀, hb₀, hx₀⟩ := cover P hp2 hp5 x hrx
    have hy₁ : nrdZ y₁ = cm ((m : ℤ), 0) Q.q := by
      apply cancel_gold P.hpos
      rw [← hb₀, ← nrdZ_mul, ← hx₀, hxn, hb₀, cm_assoc, hqp, hmp]
    have hry₁ : rdp Q.r (nrdZ y₁) = 0 := by rw [hy₁, rdp_cm Q.hr, Q.hq0, mul_zero]
    obtain ⟨z₀, a₀, ha₀, hy₀⟩ := cover Q hp2 hp5 y₁ hry₁
    have hz₀ : nrdZ z₀ = ((m : ℤ), 0) := by
      apply cancel_gold Q.hpos
      rw [← ha₀, ← nrdZ_mul, ← hy₀, hy₁, ha₀]
    have hw₀ : nrdZ (a₀ * b₀) = ((p : ℤ), 0) := by rw [nrdZ_mul, ha₀, hb₀, hqp]
    have hxz : x = z₀ * (a₀ * b₀) := by rw [hx₀, hy₀, mul_assoc]
    have hb0 : b₀ ≠ 0 := nrdZ_ne_zero P hb₀
    have hw0 : a₀ * b₀ ≠ 0 := by
      intro h0
      have := congrArg NI h0
      rw [NI_mul, (NI_eq_zero 0).2 rfl] at this
      exact Nat.mul_ne_zero (NI_pos (nrdZ_ne_zero Q ha₀)).ne' (NI_pos hb0).ne' this
    have e : (Tn ((m : ℤ), 0) ×ˢ Tn ((p : ℤ), 0)).filter (fun zw : IR × IR => zw.1 * zw.2 = x) =
        (Tn (1, 0)).image (fun c => (z₀ * hstar c, c * (a₀ * b₀))) := by
      ext ⟨z, w⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, mem_Tn, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hz, hw⟩, hzw⟩
        have hrw : rdp P.r (nrdZ w) = 0 := by rw [hw]; simp [rdp]
        obtain ⟨a', b', hb', hw'⟩ := cover P hp2 hp5 w hrw
        have ha' : nrdZ a' = Q.q := by
          apply cancel_gold P.hpos
          rw [← hb', ← nrdZ_mul, ← hw', hw, hb', hqp]
        have h1 : (z₀ * a₀) * b₀ = (z * a') * b' := by rw [mul_assoc, ← hxz, ← hzw, hw', mul_assoc]
        have hy0 : rdp P.r (nrdZ (z₀ * a₀)) ≠ 0 := by
          rw [nrdZ_mul, hz₀, ha₀, rdp_cm P.hr, rdp_nat]
          exact mul_ne_zero hm hapart
        obtain ⟨c, hc, hbc⟩ := right_unique P hb₀ hb' h1 hy0
        have h2 : z₀ * a₀ = z * (a' * c) := by
          apply mul_right_cancel_IR hb0
          rw [h1, hbc]
          simp only [mul_assoc]
        have hac : nrdZ (a' * c) = Q.q := by
          rw [nrdZ_mul, ha', hc]
          exact Prod.ext (by simp [cm]) (by simp [cm])
        have hz0 : rdp Q.r (nrdZ z₀) ≠ 0 := by rw [hz₀, rdp_nat]; exact hm
        obtain ⟨c', hc', hac'⟩ := right_unique Q ha₀ hac h2 hz0
        refine ⟨c', hc', ?_, ?_⟩
        · have h3 : z * c' * (a₀ * b₀) = z₀ * (a₀ * b₀) := by
            calc z * c' * (a₀ * b₀) = z * (c' * a₀) * b₀ := by simp only [mul_assoc]
              _ = z * (a' * c) * b₀ := by rw [hac']
              _ = z * (a' * (c * b₀)) := by simp only [mul_assoc]
              _ = z * w := by rw [← hbc, ← hw']
              _ = z₀ * (a₀ * b₀) := by rw [hzw, hxz]
          have h4 := mul_right_cancel_IR hw0 h3
          rw [← h4, mul_assoc, mul_hstar_unit hc', mul_one]
        · rw [hw', hbc, ← mul_assoc a' c b₀, hac', mul_assoc]
      · rintro ⟨c, hc, rfl, rfl⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [nrdZ_mul, nrdZ_hstar, hz₀, hc]
          exact Prod.ext (by simp [cm]) (by simp [cm])
        · rw [nrdZ_mul, hc, hw₀]
          exact Prod.ext (by simp [cm]) (by simp [cm])
        · rw [mul_assoc, ← mul_assoc (hstar c), hstar_mul_unit hc, one_mul, hxz]
    rw [e, Finset.card_image_of_injective _ (fun c c' h => mul_right_cancel_IR hw0 (congrArg Prod.snd h)), card_Tn_one]
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_product] at hcard
  simp only [smul_eq_mul] at hcard
  linarith

/-- The split prime above `p`, as in `split_count`. -/
theorem exists_gprime (p : ℕ) [Fact p.Prime] (h5 : p % 5 = 1 ∨ p % 5 = 4) : Nonempty (GPrime p) := by
  obtain ⟨r, hr⟩ := exists_root p h5
  obtain ⟨q, hq, hq0, hpos, hpos'⟩ := exists_prime_elem p hr
  exact ⟨⟨r, q, hr, hq, hq0, hpos, hpos'⟩⟩

theorem not_dvd_small (p : ℕ) [Fact p.Prime] (h5 : p % 5 = 1 ∨ p % 5 = 4) (m : ℕ) (hm : m = 2 ∨ m = 4) :
    (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have h2 : p ≠ 2 := by rintro rfl; omega
  have hp' := (Fact.out : p.Prime)
  rcases hm with rfl | rfl
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).1 hd)
  · have : p ∣ 2 := hp'.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by norm_num; exact hd)
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).1 this)

/-- The icosians of squared length `n`, as real quaternions, are those of reduced norm `n`. -/
theorem ncard_icosian (n : ℕ) :
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = n}.ncard = (Tn ((n : ℤ), 0)).card := by
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext t
  simp only [Set.mem_image, Finset.mem_coe, mem_Tn, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ht, hn⟩
    refine ⟨⟨t, ht⟩, ?_, rfl⟩
    apply gold_injective
    rw [gold_nrdZ]
    simp [gold, hn]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨mem_ring x, ?_⟩
    rw [← gold_nrdZ, hx]
    simp [gold]

/-- **600 icosians of squared length 2.** -/
theorem norm_two_ncard : {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 2}.ncard = 600 := by
  have h := ncard_icosian 2
  push_cast at h
  rw [h, count_two]

/-- **2520 icosians of squared length 4.** -/
theorem norm_four_ncard : {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 4}.ncard = 2520 := by
  have h := ncard_icosian 4
  push_cast at h
  rw [h, count_four]

theorem count_small_split (p : ℕ) [Fact p.Prime] (h5 : p % 5 = 1 ∨ p % 5 = 4) (m : ℕ) (hm : m = 2 ∨ m = 4) :
    (Tn ((m : ℤ) * p, 0)).card * 120 = (Tn ((m : ℤ), 0)).card * (120 * (p + 1) ^ 2) := by
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hp5 : p ≠ 5 := by rintro rfl; omega
  obtain ⟨P⟩ := exists_gprime p h5
  rw [count_mul P hp2 hp5 m (not_dvd_small p h5 m hm), count_split P hp2 hp5]

/-- **`600 (p + 1)²` icosians of squared length `2p`**, at every prime `p ≡ ±1 (mod 5)`. -/
theorem split_two (p : ℕ) [Fact p.Prime] (h5 : p % 5 = 1 ∨ p % 5 = 4) :
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 2 * p}.ncard = 600 * (p + 1) ^ 2 := by
  have h := ncard_icosian (2 * p)
  have hc := count_small_split p h5 2 (Or.inl rfl)
  push_cast at h hc
  rw [count_two] at hc
  rw [h]
  nlinarith

/-- **`2520 (p + 1)²` icosians of squared length `4p`**, at every prime `p ≡ ±1 (mod 5)`. -/
theorem split_four (p : ℕ) [Fact p.Prime] (h5 : p % 5 = 1 ∨ p % 5 = 4) :
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 4 * p}.ncard = 2520 * (p + 1) ^ 2 := by
  have h := ncard_icosian (4 * p)
  have hc := count_small_split p h5 4 (Or.inr rfl)
  push_cast at h hc
  rw [count_four] at hc
  rw [h]
  nlinarith

/-! ### The rungs -/

/-- **The third rung**: shell `F(6) = 8` of `E₈` in the golden window, `L₃ = 4`, has `120 · 21` points. -/
theorem rung_three : {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * 3) ∧ across v < φ⁻¹}.ncard = 120 * 21 := by
  rw [rung_count_odd (by decide : Odd 3), show lucas 3 = ((4 : ℕ) : ℤ) by decide]
  have h := ncard_icosian 4
  push_cast at h ⊢
  rw [h, count_four]

/-- **Every odd rung whose Lucas number is four times a prime** has `120 · 21 · (p + 1)²` points. -/
theorem rung_four_prime {m : ℕ} (hm : Odd m) (p : ℕ) [Fact p.Prime] (hL : lucas m = 4 * p) :
    {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * m) ∧ across v < φ⁻¹}.ncard = 120 * 21 * (p + 1) ^ 2 := by
  rw [rung_count_odd hm, hL]
  have h5 : p % 5 = 1 ∨ p % 5 = 4 := by
    obtain ⟨n, rfl⟩ := hm
    have := lucas_odd_mod5 n
    rw [hL] at this
    omega
  have := split_four p h5
  push_cast at this ⊢
  rw [this]

/-- **The ninth rung**: shell `F(18) = 2584` of `E₈` in the golden window, `L₉ = 76 = 4 · 19`, has `120 · 21 · 20² = 1,008,000`
points. -/
theorem rung_nine : {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * 9) ∧ across v < φ⁻¹}.ncard = 120 * 21 * 20 ^ 2 := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have := rung_four_prime (by decide : Odd 9) 19 (by decide)
  rw [this]

end RH.GoldenLadder

end
