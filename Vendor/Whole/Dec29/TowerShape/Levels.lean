import Vendor.Whole.Dec29.TowerShape.Exact
import Vendor.Whole.Dec29.EichlerSelbergLevel.TauLevel
import Vendor.Whole.Dec29.EichlerSelbergLevel.KHLevel
import Vendor.Whole.Dec29.EichlerSelbergLevel.TauHecke
import Vendor.Whole.Dec29.EichlerSelbergLevel.WeightsLevel

/-!
# The class-number inputs of the tower, at every level `pᵏ`, proved

Tom, 2026-12-29: "Prove TowerShape". The hypotheses `hKH`, `hES2`, `hES4`, `hτ` of `classIdentity`, `ord_zero_even`,
`ord_zero_odd` and `ss_trace_zero_odd` are Popa–Zagier at every level (`Vendor/Whole/Dec29/EichlerSelbergLevel/`:
`classSum_zero_level`, `classSum_two_level`, `classSum_four_level`, `tau_level`) read at `n = pᵏ`, where `pᵏ` is a square
exactly when `k` is even (`isSquare_prime_pow_iff`). Also `τ`'s Hecke recursion at `p` (`tau_rec`, from `tau_hecke`) and the
power sums of the roots of `X² − τ(p)X + p¹¹` (`powSum_eq_tau`: `γ₁ⁿ + γ₂ⁿ = τ(pⁿ) − p¹¹τ(pⁿ⁻²)`).
-/

set_option autoImplicit false

noncomputable section

open Finset RH.WeilES RH.LefschetzTau RH.EichlerSelbergLevel

namespace RH.TowerShape

variable (p : ℕ) [hp : Fact p.Prime]

theorem isSquare_prime_pow_iff (k : ℕ) : IsSquare (p ^ k) ↔ Even k := by
  constructor
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp at hr
      exact hp.out.ne_zero hr.1
    have h := congrArg (fun m : ℕ => m.factorization p) hr
    simp only [hp.out.factorization_pow, Finsupp.single_eq_same, Nat.factorization_mul hr0 hr0,
      Finsupp.add_apply] at h
    exact ⟨r.factorization p, h⟩
  · rintro ⟨j, rfl⟩
    exact ⟨p ^ j, by ring⟩

theorem sqInd_pow (k : ℕ) : sqInd (p ^ k) = if Even k then 1 else 0 := by
  unfold sqInd
  simp only [isSquare_prime_pow_iff p k]

theorem hKH_level : ∀ k, A p k 0 = 2 * sig (p ^ k) - lam (p ^ k) 1 + if Even k then 1 / 6 else 0 := by
  intro k
  rw [A, classSum_zero_level (pow_pos hp.out.pos k), sqInd_pow]
  simp only [sigQ, sig, lamQ, lam, pow_one]
  split_ifs <;> ring

theorem hES2_level : ∀ k, A p k 2 = -lam (p ^ k) 3 + if Even k then 3 * ((p : ℚ) ^ k) / 6 else 0 := by
  intro k
  rw [A, classSum_two_level (pow_pos hp.out.pos k), sqInd_pow]
  simp only [lamQ, lam]
  split_ifs <;> push_cast <;> ring

theorem hES4_level : ∀ k, A p k 4 = -lam (p ^ k) 5 + if Even k then 5 * ((p : ℚ) ^ k) ^ 2 / 6 else 0 := by
  intro k
  rw [A, classSum_four_level (pow_pos hp.out.pos k), sqInd_pow]
  simp only [lamQ, lam]
  split_ifs <;> push_cast <;> ring

/-- `τ(pᵏ)`, in `ℚ`. -/
def T (k : ℕ) : ℚ := ((RH.Rank16Holonomy.tau (p ^ k) : ℤ) : ℚ)

theorem hτ_level : ∀ k, T p k = -(1 / 2) * A p k 10 - (1 / 2) * lam (p ^ k) 11 +
    if Even k then 11 * ((p : ℚ) ^ k) ^ 5 / 12 else 0 := by
  intro k
  rw [T, tau_level (pow_pos hp.out.pos k), A, sqInd_pow]
  simp only [lamQ, lam]
  split_ifs <;> push_cast <;> ring

/-! ## `τ` at the powers of `p` -/

theorem tau_rec (k : ℕ) :
    RH.Rank16Holonomy.tau (p ^ (k + 2)) =
      RH.Rank16Holonomy.tau p * RH.Rank16Holonomy.tau (p ^ (k + 1)) - (p : ℤ) ^ 11 * RH.Rank16Holonomy.tau (p ^ k) := by
  have hp0 := hp.out.pos
  have h := tau_hecke p (p ^ (k + 1)) hp0 (pow_pos hp0 _)
  rw [Nat.gcd_eq_left (dvd_pow_self p (Nat.succ_ne_zero k)), hp.out.divisors, Finset.sum_pair hp.out.one_lt.ne,
    one_pow, Nat.cast_one, one_pow, one_mul, Nat.div_one,
    show p * p ^ (k + 1) = p ^ (k + 2) by ring,
    show p ^ (k + 2) / p ^ 2 = p ^ k by rw [show p ^ (k + 2) = p ^ k * p ^ 2 by ring]; exact Nat.mul_div_cancel _ (by positivity)] at h
  have e : ∀ m : ℕ, 0 < m → RH.HeckeTau.tau m = ((RH.Rank16Holonomy.tau m : ℤ) : ℂ) := fun m hm =>
    RH.EichlerSelberg.aΔ_eq_tau hm
  rw [e p hp0, e _ (pow_pos hp0 _), e _ (pow_pos hp0 _), e _ (pow_pos hp0 _)] at h
  have h' : ((RH.Rank16Holonomy.tau (p ^ (k + 2)) : ℤ) : ℂ) =
      ((RH.Rank16Holonomy.tau p * RH.Rank16Holonomy.tau (p ^ (k + 1)) - (p : ℤ) ^ 11 * RH.Rank16Holonomy.tau (p ^ k) : ℤ) : ℂ) := by
    push_cast
    linear_combination -h
  exact_mod_cast h'

theorem powSum_eq_tau : ∀ n, 1 ≤ n →
    RH.TowerCancellation.powSum (RH.Rank16Holonomy.tau p) ((p : ℤ) ^ 11) n =
      RH.Rank16Holonomy.tau (p ^ n) - if 2 ≤ n then (p : ℤ) ^ 11 * RH.Rank16Holonomy.tau (p ^ (n - 2)) else 0
  | 0, h => absurd h (by norm_num)
  | 1, _ => by simp [RH.TowerCancellation.powSum]
  | 2, _ => by
    simp only [RH.TowerCancellation.powSum, show (2 : ℕ) ≤ 2 by norm_num, if_true, show 2 - 2 = 0 by norm_num,
      pow_zero, RH.Rank16Holonomy.tau_one_vendored]
    have := tau_rec p 0
    simp only [zero_add, pow_one, pow_zero, RH.Rank16Holonomy.tau_one_vendored] at this
    rw [this]
    ring
  | n + 3, _ => by
    have h2 := powSum_eq_tau (n + 2) (by omega)
    have h1 := powSum_eq_tau (n + 1) (by omega)
    have e : RH.TowerCancellation.powSum (RH.Rank16Holonomy.tau p) ((p : ℤ) ^ 11) (n + 3) =
        RH.Rank16Holonomy.tau p * RH.TowerCancellation.powSum (RH.Rank16Holonomy.tau p) ((p : ℤ) ^ 11) (n + 2) -
          (p : ℤ) ^ 11 * RH.TowerCancellation.powSum (RH.Rank16Holonomy.tau p) ((p : ℤ) ^ 11) (n + 1) := rfl
    rw [e, h2, h1]
    simp only [show (2 : ℕ) ≤ n + 3 by omega, show (2 : ℕ) ≤ n + 2 by omega, if_true,
      show n + 3 - 2 = n + 1 by omega, show n + 2 - 2 = n by omega]
    have r1 := tau_rec p (n + 1)
    rw [show n + 1 + 2 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring] at r1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [show ¬ (2 : ℕ) ≤ 0 + 1 by norm_num, if_false, pow_zero, RH.Rank16Holonomy.tau_one_vendored,
        zero_add, pow_one] at r1 ⊢
      rw [r1]
      ring
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have r0 := tau_rec p m
      simp only [show (2 : ℕ) ≤ m + 1 + 1 by omega, if_true, show m + 1 + 1 - 2 = m by omega] at *
      rw [r1, show m + 1 + 1 = m + 2 by ring] at *
      rw [r0]
      ring

end RH.TowerShape
