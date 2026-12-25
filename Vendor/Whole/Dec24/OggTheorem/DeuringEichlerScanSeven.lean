import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerScan

/-!
# A scan over the primes in a residue class mod `8`

`rowScanMod8 r fuel n rows` walks `n, n + 1, …` for `fuel` steps; at each `n` that passes trial division by the primes
below `200` and has `n % 8 = r` it asks for the next row of `rows` (a `CertRow` of `OggCount.lean`, carrying the kernel's
check of `SsCert p s t`) to be the row of `n`. `exists_cert_of_rowScanMod8`: a passing scan gives a certificate at every
prime `p ≡ r mod 8` it covers.

On the proof path: the Deuring–Eichler bound `4 h(−p)` closes Ogg's count above `34000` when `p ≡ 3 mod 4`; the
certificates of `DeuringEichlerCerts5.lean`, …, `DeuringEichlerCerts8.lean` cover `10000 < p ≤ 34000` with `p ≡ 7 mod 8`.
-/

set_option autoImplicit false

namespace RH.OggTheorem

/-- The scan from `n` for `fuel` steps over the primes `≡ r mod 8`. -/
def rowScanMod8 (r : ℕ) : ℕ → ℕ → List CertRow → Bool
  | 0, _, _ => true
  | fuel + 1, n, rows =>
    bif trialPrime200 n && (n % 8 == r) then
      match rows with
      | row :: rest => row.p == n && rowScanMod8 r fuel (n + 1) rest
      | [] => false
    else rowScanMod8 r fuel (n + 1) rows

/-- **A passing scan gives a certificate at every prime `p ≡ r mod 8` it covers.** -/
theorem exists_cert_of_rowScanMod8 (r : ℕ) : ∀ (fuel n : ℕ) (rows : List CertRow), rowScanMod8 r fuel n rows = true →
    ∀ q, n ≤ q → q < n + fuel → q.Prime → q % 8 = r → ∃ s t, SsCert q s t = true := by
  intro fuel
  induction fuel with
  | zero => intro n rows _ q h1 h2; omega
  | succ fuel ih =>
    intro n rows h q hnq hq hqp hq8
    rw [rowScanMod8.eq_def] at h
    cases hb : (trialPrime200 n && (n % 8 == r)) with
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
      | row :: rest, h =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hr, hrest⟩ := h
        rcases Nat.eq_or_lt_of_le hnq with rfl | hlt
        · exact ⟨row.s, row.t, hr ▸ row.ok⟩
        · exact ih (n + 1) rest hrest q hlt (by omega) hqp hq8
      | [], h => exact absurd h (by simp)

end RH.OggTheorem
