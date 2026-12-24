import Vendor.Whole.Dec23.DeuringBridge.DeuringFrobenius
import Vendor.Whole.Dec21.FrontierDeSitter.PizerOrder

/-!
# Pizer's algebra `(−p, −q)` is definite and ramified exactly at `p`

For Pizer's data at `p` (`RH.PizerOrder.Data`: `q + 1 = 4s`, `qt = pc² + 1`, `−q` not a square mod `p`, `p ≠ 2`), the
algebra `ℍ[ℚ, −p, −q]` of Pizer's maximal order is definite and ramified exactly at `p` (and `∞`).

* `aniso_comm`: `ℍ[K, a, b]` is anisotropic exactly when `ℍ[K, b, a]` is.
* `pizer_nonresidue`: `s² + q t² = 0` in `𝔽_p` only at `0`.
* `aniso_iff_pizer`: `ℍ[ℚ_P, −p, −q]` is anisotropic exactly at `P = p`. At `p`, `−q` is a non-residue
  (`RH.CdData.aniso_of_nonresidue`). At `2`, `q ≡ 3 mod 4`, so `−q ≡ 1 mod 8` or `−4p − q ≡ 1 mod 8` is a square in `ℤ_2`.
  At odd `P ∣ q`, `−pc² = 1 − qt ≡ 1 mod P` is a square in `ℤ_P`. At odd `P ∤ pq`, `RH.CdData.not_aniso_odd`.
* `isDefiniteRamifiedExactlyAt_pizer`: the algebra is definite and ramified exactly at `p`, through
  `RH.CdData.isDefiniteRamifiedExactlyAt_of_aniso_iff`.
* `exists_isDefiniteRamifiedExactlyAt`: every prime has a definite algebra ramified exactly there: `(−1, −1)` at `2`,
  `(−1, −p)` at `p ≡ 3 mod 4`, Pizer's `(−p, −q)` at `p ≡ 1 mod 4` (`RH.PizerOrder.exists_data`).
* `deuringFrobenius_one_mod_four`, `deuringFrobenius_every_prime`: Deuring's Frobenius criterion at every prime, over `κ`
  algebraically closed and algebraic over `𝔽_p`, from the FLT inputs.
* `deuringEnd_every_prime`: every supersingular curve over such `κ` has endomorphism ring a maximal order of a definite
  algebra ramified exactly at `p`.

Why it is here: `deuringFrobenius_of_flt` and `deuringEnd_of_flt` take a definite algebra ramified exactly at `p`; the
record had one at `2`, at `p ≡ 3 mod 4` and at odd `p ≡ 2 mod 3`, so the primes `p ≡ 1 mod 12` were open. Pizer's algebra
closes them.
-/

set_option autoImplicit false

noncomputable section

open QuaternionAlgebra
open scoped Quaternion

namespace RH.OggShtuka

/-! ## 1. Local anisotropy -/

/-- **Swapping the generators**: `ℍ[K, a, b]` is anisotropic exactly when `ℍ[K, b, a]` is. -/
theorem aniso_comm {K : Type*} [Field K] (a b : K) : RH.CdData.Aniso K a b ↔ RH.CdData.Aniso K b a := by
  have key : ∀ a b : K, RH.CdData.Aniso K a b → RH.CdData.Aniso K b a := by
    intro a b h
    rw [RH.CdData.aniso_iff_coords] at h ⊢
    intro x₀ x₁ x₂ x₃ hx
    obtain ⟨h0, h2, h1, h3⟩ := h x₀ x₂ x₁ x₃ (by linear_combination hx)
    exact ⟨h0, h1, h2, h3⟩
  exact ⟨key a b, key b a⟩

/-- **`−q` is not a square mod `p`**: `s² + q t² = 0` in `𝔽_p` only at `s = t = 0`. -/
theorem pizer_nonresidue {p : ℕ} [Fact p.Prime] (D : RH.PizerOrder.Data p) :
    ∀ s t : ZMod p, s ^ 2 + ((D.q : ℤ) : ZMod p) * t ^ 2 = 0 → s = 0 ∧ t = 0 := by
  intro s t h
  by_cases ht : t = 0
  · subst ht
    rw [zero_pow two_ne_zero, mul_zero, add_zero] at h
    exact ⟨pow_eq_zero_iff two_ne_zero |>.mp h, rfl⟩
  · exfalso
    apply D.hns (s / t)
    rw [div_pow, zero_mul, add_zero, div_eq_iff (pow_ne_zero 2 ht)]
    linear_combination h

/-- **Pizer's algebra is anisotropic exactly at `p`**: for every prime `P`, `ℍ[ℚ_P, −p, −q]` is anisotropic exactly when
`P = p`. -/
theorem aniso_iff_pizer {p : ℕ} [hp : Fact p.Prime] (D : RH.PizerOrder.Data p) (P : ℕ) [hP : Fact P.Prime] :
    RH.CdData.Aniso ℚ_[P] ((-(p : ℤ) : ℤ) : ℚ_[P]) ((-D.q : ℤ) : ℚ_[P]) ↔ P = p := by
  have hp2 := D.hp2
  have hq0 := D.hq0
  have hq := D.hq
  have ht := D.ht
  have hpodd : (p : ℤ) % 2 = 1 := by
    have := (hp.out.eq_two_or_odd).resolve_left hp2
    omega
  constructor
  · intro h
    by_contra hPp
    by_cases h2 : P = 2
    · subst h2
      have h8 : D.q % 8 = 3 ∨ D.q % 8 = 7 := by omega
      rcases h8 with h8 | h8
      · obtain ⟨z, hz⟩ := RH.CdData.exists_sq_two (-(p : ℤ) * 2 ^ 2 + -D.q * 1 ^ 2 - -(p : ℤ) * -D.q * 0 ^ 2)
          (by ring_nf; omega)
        exact RH.CdData.not_aniso_of_int_sq (-(p : ℤ)) (-D.q) 2 1 0 z hz (by ring_nf; omega) h
      · obtain ⟨z, hz⟩ := RH.CdData.exists_sq_two (-(p : ℤ) * 0 ^ 2 + -D.q * 1 ^ 2 - -(p : ℤ) * -D.q * 0 ^ 2)
          (by ring_nf; omega)
        exact RH.CdData.not_aniso_of_int_sq (-(p : ℤ)) (-D.q) 0 1 0 z hz (by ring_nf; omega) h
    by_cases hPq : (P : ℤ) ∣ D.q
    · have e : -(p : ℤ) * D.c ^ 2 + -D.q * 0 ^ 2 - -(p : ℤ) * -D.q * 0 ^ 2 - 1 = -(D.q * D.t) := by
        rw [ht]; ring
      obtain ⟨z, hz⟩ := RH.CdData.exists_sq_of_odd h2
        (-(p : ℤ) * D.c ^ 2 + -D.q * 0 ^ 2 - -(p : ℤ) * -D.q * 0 ^ 2) (by
          rw [e, dvd_neg]
          exact dvd_mul_of_dvd_left hPq _)
      refine RH.CdData.not_aniso_of_int_sq (-(p : ℤ)) (-D.q) D.c 0 0 z hz ?_ h
      intro h0
      have h1 : D.q * D.t = 1 := by linear_combination ht - h0
      have hdvd1 : (P : ℤ) ∣ 1 := hPq.trans ⟨D.t, h1.symm⟩
      have hP1 : (P : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) hdvd1
      exact hP.out.one_lt.ne' (by exact_mod_cast hP1)
    · exact RH.CdData.not_aniso_odd h2 (-(p : ℤ)) (-D.q) (RH.CdData.not_dvd_neg_of_ne p hp.out hPp)
        (by rwa [dvd_neg]) h
  · intro hPp
    subst hPp
    have := RH.CdData.aniso_of_nonresidue D.q (pizer_nonresidue D)
    rw [aniso_comm] at this
    push_cast at this ⊢
    exact this

/-! ## 2. Ramified exactly at `p` -/

/-- **Pizer's algebra is definite and ramified exactly at `p`**: `ℍ[ℚ, −p, −q]` for Pizer's data at `p`. -/
theorem isDefiniteRamifiedExactlyAt_pizer {p : ℕ} [hp : Fact p.Prime] (D : RH.PizerOrder.Data p) :
    IsDefiniteRamifiedExactlyAt (-(p : ℚ)) (-(D.q : ℚ)) p := by
  have := RH.CdData.isDefiniteRamifiedExactlyAt_of_aniso_iff (-(p : ℤ)) (-D.q) p hp.out
    (by have := hp.out.pos; omega) (by have := D.hq0; omega) (aniso_iff_pizer D)
  push_cast at this
  exact this

/-- **Every prime has a definite algebra ramified exactly there**: `(−1, −1)` at `2`, `(−1, −p)` at `p ≡ 3 mod 4`, and
Pizer's `(−p, −q)` at `p ≡ 1 mod 4`. -/
theorem exists_isDefiniteRamifiedExactlyAt (p : ℕ) [hp : Fact p.Prime] :
    ∃ a b : ℚ, IsDefiniteRamifiedExactlyAt a b p := by
  by_cases h2 : p = 2
  · subst h2
    exact ⟨-1, -1, RH.CdData.isDefiniteRamifiedExactlyAt_two⟩
  have hodd : p % 2 = 1 := (hp.out.eq_two_or_odd).resolve_left h2
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h4 | h4
  · exact ⟨_, _, isDefiniteRamifiedExactlyAt_pizer (RH.PizerOrder.exists_data p h4).some⟩
  · exact ⟨_, _, RH.CdData.isDefiniteRamifiedExactlyAt_neg_one_family p hp.out h4⟩

/-! ## 3. Deuring at every prime -/

/-- **Deuring's Frobenius criterion at every prime `p ≡ 1 mod 4`**, through Pizer's algebra `(−p, −q)`. -/
theorem deuringFrobenius_one_mod_four (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0})
    (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1)
    (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ]
    [Algebra.IsAlgebraic (ZMod p) κ] (X : WeierstrassCurve κ) [X.IsElliptic]
    (hss : ∀ P : X.toAffine.Point, p • P = 0 → P = 0) :
    X.j ^ p = X.j ↔ EndHasSqrtNeg κ X p :=
  deuringFrobenius_of_flt hD hCD hfin p (by omega)
    (isDefiniteRamifiedExactlyAt_pizer (RH.PizerOrder.exists_data p hp4).some) κ X hss

/-- **Deuring's Frobenius criterion at every prime**: over `κ` algebraically closed and algebraic over `𝔽_p`, a
supersingular curve has `j^p = j` exactly when its endomorphism ring contains a square root of `−p`. On the proof path:
`DeuringFrobenius` (the node of `OggRings`) at every prime, for `κ` algebraic over `𝔽_p`, from the FLT inputs. -/
theorem deuringFrobenius_every_prime (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0})
    (p : ℕ) [Fact p.Prime]
    (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ]
    [Algebra.IsAlgebraic (ZMod p) κ] (X : WeierstrassCurve κ) [X.IsElliptic]
    (hss : ∀ P : X.toAffine.Point, p • P = 0 → P = 0) :
    X.j ^ p = X.j ↔ EndHasSqrtNeg κ X p := by
  by_cases h2 : p = 2
  · subst h2
    exact deuringFrobenius_two hD hCD hfin X hss
  · obtain ⟨a, b, hdef⟩ := exists_isDefiniteRamifiedExactlyAt p
    exact deuringFrobenius_of_flt hD hCD hfin p h2 hdef κ X hss

/-- **Deuring's endomorphism theorem at every prime**: over `κ` algebraically closed and algebraic over `𝔽_p`, every
supersingular curve's endomorphism ring is isomorphic to a maximal order of a definite quaternion algebra ramified exactly
at `p`. -/
theorem deuringEnd_every_prime (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0})
    (p : ℕ) [Fact p.Prime]
    (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ]
    [Algebra.IsAlgebraic (ZMod p) κ] (X : WeierstrassCurve κ) [X.IsElliptic]
    (hss : ∀ P : X.toAffine.Point, p • P = 0 → P = 0) :
    ∃ (a b : ℚ) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (θ : ↥(WeierstrassCurve.rationalEndSubring κ X) →+* ℍ[ℚ, a, b]),
      IsDefiniteRamifiedExactlyAt a b p ∧ IsMaximalOrder Λ ∧ Function.Injective θ ∧
        Set.range θ = (Λ : Set ℍ[ℚ, a, b]) := by
  obtain ⟨a, b, hdef⟩ := exists_isDefiniteRamifiedExactlyAt p
  obtain ⟨Λ, θ, hΛ, hθ, hθΛ⟩ := deuringEnd_of_flt hD hCD hfin p κ a b hdef X hss
  exact ⟨a, b, Λ, θ, hdef, hΛ, hθ, hθΛ⟩

end RH.OggShtuka
