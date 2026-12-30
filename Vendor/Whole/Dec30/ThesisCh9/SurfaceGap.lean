import Vendor.Whole.Dec23.FltInputs.EveryLevel
import Vendor.Whole.Dec23.FltInputs.DegeneracyIntegral

/-!
# Thesis chapter 9: the four condensates on one critical surface, as an operator bound at every level

Tom, 2026-12-30: "find the insights, hypothesis make the join", "try and prove from the lean the fundamental math".

`thesis_final` ch. 9 §9.3.7 (addendum of 2026-11-16) puts letters of several degrees on one graph: the quadratic form
`I − Σ_q z_q T_q`, one critical surface `Σ_q z_q (q + 1) = 1`, the constant vector condensing on it, and "the cuspidal modes
then see `1 − Σ_q z_q a_f(q)`". `RH.FrobeniusCouplings.multi_prime_gap` proved the eigenvalue algebra of that sentence with
Ramanujan at each prime as a hypothesis and one joint eigenvalue per prime.

**The theorem here** needs neither: on the cusp space (weighted sum zero) the operator itself satisfies
`⟨u, (I − Σ z_q T_q) u⟩_m ≥ (Σ z_q (√q − 1)²) ‖u‖²_m` for every finite set of primes, every choice of nonnegative couplings
on the surface, at every prime level `p`, on the supersingular counts of the FLT body.
* `pair_le`: one family with the Ramanujan field gives `⟨u, T u⟩_m ≤ 2√q ‖u‖²_m` on the cusp space (from `‖T u‖² ≤ 4q ‖u‖²`
  by `0 ≤ Σ m (2√q u − T u)²`; no spectral theorem).
* `surface_gap`: any families with one set of masses, on the surface.
* `surface_gap_every_level`: at every prime level, with the families of `RH.FltInputs.ramanujan_every_level`, whose
  masses `1/w(x)` are the same at every prime `ℓ`.

**What it teaches.** The several forces of §9.3.7 share one positive-definite gap with no joint diagonalisation: the bound
on the surface is the convex combination of the single-prime floors, the same at every level and for every cusp vector, so
the critical surface is a stable vacuum for all its couplings at once. It also says the gap floor of the combined letter is
attained only where every `T_q` sits at its own Ramanujan edge simultaneously; whether that corner is approached along the
tower is the two-prime law `RH.SerreLaw.jointLaw` (independent prime angles), not written here.

**Triviality check.** `pair_le` is Cauchy–Schwarz in the mass inner product written as a square; the content is the
Ramanujan field at every level (FLT) and that the masses do not depend on the prime.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh9

open Real Finset YangMills

variable {ι : Type*} [Fintype ι]

/-- **One family on the cusp space**: `Σ m u (T u) ≤ 2√q Σ m u²`. -/
theorem pair_le (F : HalfStepFamily ι) (hR : F.Ramanujan) (hq : 0 < F.q) (u : ι → ℝ) (hu : ∑ i, F.mass i * u i = 0) :
    ∑ i, F.mass i * u i * (∑ j, (F.count i j : ℝ) * u j) ≤ 2 * √(F.q : ℝ) * ∑ i, F.mass i * u i ^ 2 := by
  set v : ι → ℝ := fun i => ∑ j, (F.count i j : ℝ) * u j with hv
  set A := ∑ i, F.mass i * u i ^ 2
  set B := ∑ i, F.mass i * v i ^ 2
  set X := ∑ i, F.mass i * u i * v i
  have hB : B ≤ 4 * (F.q : ℝ) * A := hR u hu
  have hq0 : (0 : ℝ) < F.q := by exact_mod_cast hq
  set t : ℝ := 2 * √(F.q : ℝ) with ht
  have hs : 0 < √(F.q : ℝ) := Real.sqrt_pos.2 hq0
  have hss : √(F.q : ℝ) * √(F.q : ℝ) = F.q := Real.mul_self_sqrt hq0.le
  have key : 0 ≤ ∑ i, F.mass i * (t * u i - v i) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (F.mass_pos i).le (sq_nonneg _)
  have expand : ∑ i, F.mass i * (t * u i - v i) ^ 2 = t ^ 2 * A - 2 * t * X + B := by
    have : ∀ i, F.mass i * (t * u i - v i) ^ 2 =
        t ^ 2 * (F.mass i * u i ^ 2) - 2 * t * (F.mass i * u i * v i) + F.mass i * v i ^ 2 := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
  rw [expand] at key
  have ht2 : t ^ 2 = 4 * (F.q : ℝ) := by rw [ht]; nlinarith
  show X ≤ t * A
  rw [ht2] at key
  have h8 : 2 * t * X ≤ 8 * (F.q : ℝ) * A := by linarith
  have e8 : 2 * t * (t * A) = 8 * (F.q : ℝ) * A := by
    rw [show 2 * t * (t * A) = 2 * t ^ 2 * A by ring, ht2]; ring
  have h8' : 2 * t * X ≤ 2 * t * (t * A) := by rw [e8]; exact h8
  exact le_of_mul_le_mul_left h8' (by positivity)

/-- **The critical surface gap**: for families with one set of masses `m` and the Ramanujan field, nonnegative couplings
with `Σ z_s (q_s + 1) = 1`, every cusp vector `u` has `⟨u, (I − Σ z_s T_s) u⟩_m ≥ (Σ z_s (√q_s − 1)²) ‖u‖²_m`. -/
theorem surface_gap {κ : Type*} (S : Finset κ) (F : κ → HalfStepFamily ι) (m : ι → ℝ) (hm : ∀ s ∈ S, (F s).mass = m)
    (hR : ∀ s ∈ S, (F s).Ramanujan) (hq : ∀ s ∈ S, 0 < (F s).q) (z : κ → ℝ) (hz : ∀ s ∈ S, 0 ≤ z s)
    (hsurf : ∑ s ∈ S, z s * (((F s).q : ℝ) + 1) = 1) (u : ι → ℝ) (hu : ∑ i, m i * u i = 0) :
    (∑ s ∈ S, z s * (√((F s).q : ℝ) - 1) ^ 2) * ∑ i, m i * u i ^ 2 ≤
      ∑ i, m i * u i ^ 2 - ∑ s ∈ S, z s * ∑ i, m i * u i * ∑ j, ((F s).count i j : ℝ) * u j := by
  set A := ∑ i, m i * u i ^ 2
  have hX : ∀ s ∈ S, z s * ∑ i, m i * u i * ∑ j, ((F s).count i j : ℝ) * u j ≤ z s * (2 * √((F s).q : ℝ) * A) :=
    fun s hs => by
      have h := pair_le (F s) (hR s hs) (hq s hs) u (by rw [hm s hs]; exact hu)
      rw [hm s hs] at h
      exact mul_le_mul_of_nonneg_left h (hz s hs)
  have hsum := Finset.sum_le_sum hX
  have hfl : ∀ s ∈ S, z s * (√((F s).q : ℝ) - 1) ^ 2 * A =
      z s * (((F s).q : ℝ) + 1) * A - z s * (2 * √((F s).q : ℝ) * A) := fun s hs => by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ ((F s).q : ℝ) by positivity)
    linear_combination (z s * A) * this
  have hL : (∑ s ∈ S, z s * (√((F s).q : ℝ) - 1) ^ 2) * A =
      (∑ s ∈ S, z s * (((F s).q : ℝ) + 1)) * A - ∑ s ∈ S, z s * (2 * √((F s).q : ℝ) * A) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hfl
  rw [hL, hsurf, one_mul]
  linarith

/-- **At every prime level, on the supersingular counts**: for every prime `p`, every finite set `S` of primes other than
`p` and nonnegative couplings on the surface `Σ z_ℓ (ℓ + 1) = 1`, the Hecke steps of the FLT body (`ramanujan_every_level`)
satisfy the critical-surface gap on every cusp vector of the masses `1/w(x)`. -/
theorem surface_gap_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (S : Finset Nat.Primes) (hSp : ∀ ℓ ∈ S, (ℓ : ℕ) ≠ p) (z : Nat.Primes → ℝ) (hz : ∀ ℓ ∈ S, 0 ≤ z ℓ)
    (hsurf : ∑ ℓ ∈ S, z ℓ * (((ℓ : ℕ) : ℝ) + 1) = 1) :
    ∃ F : Nat.Primes → HalfStepFamily ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A)),
      (∀ ℓ ∈ S, (F ℓ).q = ℓ ∧ (F ℓ).Ramanujan ∧ ∀ i, (F ℓ).mass i = 1 / (ModularCurve.placeWidthChar p 1 i.1 : ℝ)) ∧
      ∀ u : ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ,
        ∑ i, 1 / (ModularCurve.placeWidthChar p 1 i.1 : ℝ) * u i = 0 →
        (∑ ℓ ∈ S, z ℓ * (√((ℓ : ℕ) : ℝ) - 1) ^ 2) * ∑ i, 1 / (ModularCurve.placeWidthChar p 1 i.1 : ℝ) * u i ^ 2 ≤
          ∑ i, 1 / (ModularCurve.placeWidthChar p 1 i.1 : ℝ) * u i ^ 2 -
            ∑ ℓ ∈ S, z ℓ * ∑ i, 1 / (ModularCurve.placeWidthChar p 1 i.1 : ℝ) * u i *
              ∑ j, ((F ℓ).count i j : ℝ) * u j := by
  classical
  have hex : ∀ ℓ : Nat.Primes, ∃ F : HalfStepFamily ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A)),
      ℓ ∈ S → (F.q = ℓ ∧ F.Ramanujan ∧ ∀ i, F.mass i = 1 / (ModularCurve.placeWidthChar p 1 i.1 : ℝ)) := by
    intro ℓ
    by_cases hℓ : ℓ ∈ S
    · have : NeZero (ℓ : ℕ) := ⟨ℓ.2.ne_zero⟩
      obtain ⟨F, h1, -, h3, h4⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ (hSp ℓ hℓ)
        (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional (IsLocalRing.ResidueField A) 1 ℓ)
        (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional (IsLocalRing.ResidueField A) 1 ℓ)
      exact ⟨F, fun _ => ⟨h1, h4, h3⟩⟩
    · obtain ⟨q₀, hq₀S⟩ : ∃ q₀ : Nat.Primes, q₀ ∈ S := by
        by_contra hne
        push Not at hne
        have : S = ∅ := Finset.eq_empty_of_forall_notMem hne
        rw [this, Finset.sum_empty] at hsurf
        exact zero_ne_one hsurf
      have : NeZero (q₀ : ℕ) := ⟨q₀.2.ne_zero⟩
      obtain ⟨F, -, -, -, -⟩ := RH.FltInputs.ramanujan_every_level p hp A hA q₀ (hSp q₀ hq₀S)
        (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional (IsLocalRing.ResidueField A) 1 q₀)
        (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional (IsLocalRing.ResidueField A) 1 q₀)
      exact ⟨F, fun h => absurd h hℓ⟩
  choose F hF using hex
  refine ⟨F, fun ℓ hℓ => hF ℓ hℓ, fun u hu => ?_⟩
  have h := surface_gap S F (fun i => 1 / (ModularCurve.placeWidthChar p 1 i.1 : ℝ))
    (fun ℓ hℓ => funext (hF ℓ hℓ).2.2) (fun ℓ hℓ => (hF ℓ hℓ).2.1)
    (fun ℓ hℓ => by rw [(hF ℓ hℓ).1]; exact ℓ.2.pos) z hz
    ((Finset.sum_congr rfl fun ℓ hℓ => by rw [(hF ℓ hℓ).1]).trans hsurf) u hu
  have he : ∑ ℓ ∈ S, z ℓ * (√(((F ℓ).q : ℕ) : ℝ) - 1) ^ 2 = ∑ ℓ ∈ S, z ℓ * (√((ℓ : ℕ) : ℝ) - 1) ^ 2 :=
    Finset.sum_congr rfl fun ℓ hℓ => by rw [(hF ℓ hℓ).1]
  rw [he] at h
  exact h

end RH.ThesisCh9
