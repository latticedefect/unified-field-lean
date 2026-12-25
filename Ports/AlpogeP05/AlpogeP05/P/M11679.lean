module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M11679.lean`, readable `P/DiophantineApplications/SuperellipticHeights/MaxCondition.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
public import AlpogeP05.P.M15260  -- PORT: their `P.M15260`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

namespace w000636

open w351061 w387988 Polynomial

def w043280 (A : ℕ → ℕ → ℕ) : Prop := ∀ d n : ℕ, w588642 d (1 / ((n : ℝ) + 1)) (A d n)

def w755662 (c : ℝ) : Prop :=
  ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)

def w571842 (n : ℕ) (c : ℝ) : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ w081043 ℂ n f →
    ∀ (H : ℝ) (m x y : ℤ), (∀ i, |(f.coeff i : ℝ)| ≤ H) → m ≠ 0 → w009707 n f x y = m →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤ c * Real.log (max (max H |(m : ℝ)|) 2)

def w855830 (n : ℕ) (c : ℝ) : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ w081043 ℂ n f →
    ∀ (H : ℝ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ m u x y : ℤ, (∀ i, |(f.coeff i : ℝ)| ≤ H) →
      m ≠ 0 → u ≠ 0 → (∀ p ∈ u.natAbs.primeFactors, p ∈ S) → IsCoprime x y →
      w009707 n f x y = m * u →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
        c * (Real.log (max (max H |(m : ℝ)|) 2) + ∑ p ∈ S, Real.log p)

def w249375 (k H c : ℕ) : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ k → (∀ i, |f.coeff i| ≤ (H : ℤ)) → 2 ≤ (f.rootSet ℂ).ncard →
    ∀ (x y : ℤ) (m : ℕ), 2 ≤ |y| → f.eval x = y ^ m → m ≤ c

def w969473 (C : ℕ → ℕ) : Prop := ∀ d, w874366 d (C d)

def w503791 (C : ℕ → ℕ) : Prop := ∀ d, w368829 d (C d)

def w545453 (C : ℕ → ℕ) : Prop := ∀ d, w383149 d (C d)

def w632994 (C : ℕ → ℕ) : Prop := ∀ d, w774831 d (C d)

def w448579 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d k, 3 ≤ k → w929200 d k {2} (C d k)

def w610869 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d k, 2 ≤ k → w929200 d k {m | 3 ≤ m} (C d k)

def w666079 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ d n N : ℕ, ∀ ε : ℝ, 3 ≤ n → 1 / ((N : ℝ) + 1) ≤ ε → w344541 d n ε (C d n N)

def w342834 (C : ℕ → ℕ) : Prop := ∀ d, w215206 d (C d)

def w157527 (c : ℕ) : Prop := w755662 c

def w713787 (C : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → w571842 n (C n)

def w403014 (C : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → w855830 n (C n)

def w070140 (C : ℕ → ℕ → ℕ) : Prop := ∀ k H, w249375 k H (C k H)

end w000636

end AlpogeP05  -- PORT: see the namespace line
