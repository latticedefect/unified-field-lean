import Vendor.Whole.Dec24.OggTheorem.OggCount

/-!
# A scan over the primes `p ≡ 3 mod 8`

`rowScan8 fuel n rows` walks `n, n + 1, …` for `fuel` steps; at each `n` that passes trial division by the primes below
`200` and has `n % 8 = 3` it asks for the next row of `rows` (a `CertRow` of `OggCount.lean`, carrying the kernel's check
of `SsCert p s t`) to be the row of `n`. `exists_cert_of_rowScan8`: a passing scan gives a certificate at every prime
`p ≡ 3 mod 8` it covers. Trial division by the primes below `200` decides primality up to `40000`.

On the proof path: the Deuring–Eichler bound `4 h(−p)` closes Ogg's count above `34000` when `p ≡ 3 mod 8`; the
certificates of `DeuringEichlerCerts1.lean`, …, `DeuringEichlerCerts4.lean` cover `10000 < p ≤ 34000`.
-/

set_option autoImplicit false

namespace RH.OggTheorem

/-- The primes below `200`. -/
def smallPrimes200 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
    113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]

/-- `2 ≤ n` and trial division by the primes below `200` finds no factor. -/
def trialPrime200 (n : ℕ) : Bool :=
  Nat.ble 2 n && trialAux n smallPrimes200

theorem trialPrime200_of_prime {n : ℕ} (hn : n.Prime) : trialPrime200 n = true := by
  simp only [trialPrime200, Bool.and_eq_true, Nat.ble_eq]
  exact ⟨hn.two_le, trialAux_of_prime hn smallPrimes200 (by decide)⟩

/-- The scan from `n` for `fuel` steps over the primes `≡ 3 mod 8`. -/
def rowScan8 : ℕ → ℕ → List CertRow → Bool
  | 0, _, _ => true
  | fuel + 1, n, rows =>
    bif trialPrime200 n && (n % 8 == 3) then
      match rows with
      | r :: rest => r.p == n && rowScan8 fuel (n + 1) rest
      | [] => false
    else rowScan8 fuel (n + 1) rows

/-- **A passing scan gives a certificate at every prime `p ≡ 3 mod 8` it covers.** -/
theorem exists_cert_of_rowScan8 : ∀ (fuel n : ℕ) (rows : List CertRow), rowScan8 fuel n rows = true →
    ∀ q, n ≤ q → q < n + fuel → q.Prime → q % 8 = 3 → ∃ s t, SsCert q s t = true := by
  intro fuel
  induction fuel with
  | zero => intro n rows _ q h1 h2; omega
  | succ fuel ih =>
    intro n rows h q hnq hq hqp hq8
    rw [rowScan8.eq_def] at h
    cases hb : (trialPrime200 n && (n % 8 == 3)) with
    | false =>
      simp only [hb, cond_false] at h
      rcases Nat.eq_or_lt_of_le hnq with rfl | hlt
      · exfalso
        simp only [trialPrime200_of_prime hqp, Bool.true_and, beq_iff_eq] at hb
        exact absurd hq8 (by simpa using hb)
      · exact ih (n + 1) rows h q hlt (by omega) hqp hq8
    | true =>
      simp only [hb, cond_true] at h
      match rows, h with
      | r :: rest, h =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hr, hrest⟩ := h
        rcases Nat.eq_or_lt_of_le hnq with rfl | hlt
        · exact ⟨r.s, r.t, hr ▸ r.ok⟩
        · exact ih (n + 1) rest hrest q hlt (by omega) hqp hq8
      | [], h => exact absurd h (by simp)

end RH.OggTheorem
