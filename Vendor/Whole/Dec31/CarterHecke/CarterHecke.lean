import Vendor.Whole.Dec26.DiracTwistor.CarterTwistor
import Vendor.Whole.Dec26.DiracTwistor.AngularValues
import Vendor.Whole.Dec29.GLnGalois.Statement

/-!
# Carter's constant reads the Hecke quadratic, and the electron's values are the weights of forms

Tom, 2026-12-31: "why dont we make a bigger deal about carteres constant", then "Prove the two joins to the Hecke quadratic and to
Δ's weights, then give it a page".

The tree has Carter's constant of every geodesic of Kerr's hole (`RH.GravityLaw.KerrGeodesic.carter`, constant by
`carter_const`), its origin in the twistor (`RH.DiracTwistor.carter_eq_size`, `carter_const_of_twistor`: Walker and Penrose), and
the electron's square root of it (`RH.DiracTwistor.holeSymb_sq`), whose values without spin are `±(n + |k| + ½)`
(`constant_exact`, `constant_taken`). It also has the hole of a step: at a prime `q` an eigenvalue `λ` gives `X² − λX + q`, whose
two roots are twice the two horizons of the hole of mass `λ/4` and spin `√q/2` (`docs/record/the-step.md`).

**1. Carter's constant is the coefficient of the Hecke quadratic.**
* `del_hole`: for the hole of a step, `Δ(r) = H(2r)/4`, `H(X) = X² − λX + q`.
* **`carter_hecke`**: the radial equation is `(Σ ṙ)² = (E(r² + a²) − aL)² − (H(2r)/4)(K + μ²r²)`: Carter's constant enters the radial motion
  multiplied by Hecke's quadratic at `2r`.
* **`carter_frobenius`**: with the Frobenius roots `α + β = λ`, `αβ = q`, the factor is `(r − α/2)(r − β/2)`, the distances to the two
  horizons, which sit at half the Frobenius roots. Carter's constant drops out of the radial motion exactly at the horizons.
* `carter_light_hecke`: for light, `H(2r) · K = 4(P − Σṙ)(P + Σṙ)`, one factor for each of the hole's two light directions.
* **`carter_prime_hole`**: for the hole of the prime `q` (`λ = q + 1`, Frobenius roots `q` and `1`), the factor is `(r − q/2)(r − ½)`.

**2. The electron's values without spin are the exponents at infinity of holomorphic forms of odd weight.**
* **`electron_values_eq_exponents`**: around a hole without spin, with axial angular momentum `|k| = m + ½`, the electron's constant takes
  exactly the values `±N`, `N ≥ m + 1`, and `N = kindS (.hol (2N))` is the exponent at infinity, in constantterm/gln's normalisation,
  of a holomorphic eigenform of weight `2N + 1` (`RH.GLnGalois.kindS`: `.hol w ↦ w/2`). The electron's total angular momentum is
  `j = N − ½`, its multiplet has dimension `2j + 1 = 2N`, and a form of weight `2N + 1` has its discrete series at infinity with the
  infinitesimal character of the rotation representation of that dimension (Harish-Chandra; not in Lean). This is Tom's "spin =
  (N − 1)/2" with the multiplet's dimension `2N` in the place of `N`: `j = (2N − 1)/2`.

**Correction to what was announced.** The electron's values are whole numbers, so they match forms of odd weight, not `Δ`'s exponents
`±11/2`. The level-one forms (`Δ`, `E₄Δ`, …, even weight) have half-integer exponents, which a field of whole spin would give
(`K + ¼ = (ℓ + ½)²` for the scalar wave); the scalar wave's angular values around the hole are not in the tree.

**Triviality.** `carter_hecke` and its corollaries are the radial equation with the tree's identification of the hole of a step
substituted; their content is where Carter's constant sits, as the coefficient of Hecke's quadratic. `electron_values_eq_exponents`
restates `constant_exact` and `constant_taken` as one set equality; its content is that the two sets are the same, and the reason
for that (Harish-Chandra's matching of the discrete series with the finite-dimensional representations) is not proved here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CarterHecke

open Real RH.GravityLaw RH.GravityLaw.Horizon RH.GravityLaw.KerrGeodesic

/-! ## 1. Carter's constant and the Hecke quadratic -/

/-- Hecke's quadratic at a prime: `X² − λX + q`. -/
def heckeQ (lam q X : ℝ) : ℝ := X ^ 2 - lam * X + q

/-- **The hole of a step**, of mass `λ/4` and spin `√q/2`: `Δ(r) = H(2r)/4`. -/
theorem del_hole (lam q r : ℝ) (hq : 0 ≤ q) : Del (lam / 4) (√q / 2) r = heckeQ lam q (2 * r) / 4 := by
  unfold Del heckeQ
  rw [div_pow, Real.sq_sqrt hq]
  ring

theorem heckeQ_roots {lam q α β : ℝ} (hs : α + β = lam) (hm : α * β = q) (X : ℝ) :
    heckeQ lam q X = (X - α) * (X - β) := by
  unfold heckeQ
  rw [← hs, ← hm]
  ring

/-- **Carter's constant is the coefficient of the Hecke quadratic in the radial motion** of the hole of a step. -/
theorem carter_hecke {lam q : ℝ} (hq : 0 ≤ q) {γ : ℝ → Coord 4} {t : ℝ} (hp : γ t ∈ kerrDomain (lam / 4) (√q / 2)) :
    (Sig (√q / 2) (γ t 1) (γ t 2) * vel γ t 1) ^ 2 =
      (energy (lam / 4) (√q / 2) γ t * (γ t 1 ^ 2 + (√q / 2) ^ 2) - √q / 2 * angMomZ (lam / 4) (√q / 2) γ t) ^ 2 -
        heckeQ lam q (2 * γ t 1) / 4 *
          (carter (lam / 4) (√q / 2) γ t + massSq (lam / 4) (√q / 2) γ t * γ t 1 ^ 2) := by
  rw [radial_equation hp, del_hole lam q _ hq]

/-- **With the Frobenius roots**: Carter's constant enters multiplied by the distances `(r − α/2)(r − β/2)` to the two horizons. -/
theorem carter_frobenius {lam q α β : ℝ} (hq : 0 ≤ q) (hs : α + β = lam) (hm : α * β = q) {γ : ℝ → Coord 4} {t : ℝ}
    (hp : γ t ∈ kerrDomain (lam / 4) (√q / 2)) :
    (Sig (√q / 2) (γ t 1) (γ t 2) * vel γ t 1) ^ 2 =
      (energy (lam / 4) (√q / 2) γ t * (γ t 1 ^ 2 + (√q / 2) ^ 2) - √q / 2 * angMomZ (lam / 4) (√q / 2) γ t) ^ 2 -
        (γ t 1 - α / 2) * (γ t 1 - β / 2) *
          (carter (lam / 4) (√q / 2) γ t + massSq (lam / 4) (√q / 2) γ t * γ t 1 ^ 2) := by
  rw [carter_hecke hq hp, heckeQ_roots hs hm]
  ring

/-- **For light**: `H(2r) · K = 4 (P − Σṙ)(P + Σṙ)`, one factor for each of the hole's light directions. -/
theorem carter_light_hecke {lam q : ℝ} (hq : 0 ≤ q) {γ : ℝ → Coord 4} {t : ℝ}
    (hp : γ t ∈ kerrDomain (lam / 4) (√q / 2)) (h0 : massSq (lam / 4) (√q / 2) γ t = 0) :
    heckeQ lam q (2 * γ t 1) * carter (lam / 4) (√q / 2) γ t =
      4 * ((energy (lam / 4) (√q / 2) γ t * (γ t 1 ^ 2 + (√q / 2) ^ 2) - √q / 2 * angMomZ (lam / 4) (√q / 2) γ t -
          Sig (√q / 2) (γ t 1) (γ t 2) * vel γ t 1) *
        (energy (lam / 4) (√q / 2) γ t * (γ t 1 ^ 2 + (√q / 2) ^ 2) - √q / 2 * angMomZ (lam / 4) (√q / 2) γ t +
          Sig (√q / 2) (γ t 1) (γ t 2) * vel γ t 1)) := by
  have h := RH.DiracTwistor.carter_light hp h0
  rw [del_hole lam q _ hq] at h
  linear_combination 4 * h

/-- **The hole of the prime `q`** (`λ = q + 1`, Frobenius roots `q` and `1`): Carter's constant enters through `(r − q/2)(r − ½)`. -/
theorem carter_prime_hole {q : ℝ} (hq : 0 ≤ q) {γ : ℝ → Coord 4} {t : ℝ} (hp : γ t ∈ kerrDomain ((q + 1) / 4) (√q / 2)) :
    (Sig (√q / 2) (γ t 1) (γ t 2) * vel γ t 1) ^ 2 =
      (energy ((q + 1) / 4) (√q / 2) γ t * (γ t 1 ^ 2 + (√q / 2) ^ 2) - √q / 2 * angMomZ ((q + 1) / 4) (√q / 2) γ t) ^ 2 -
        (γ t 1 - q / 2) * (γ t 1 - 1 / 2) *
          (carter ((q + 1) / 4) (√q / 2) γ t + massSq ((q + 1) / 4) (√q / 2) γ t * γ t 1 ^ 2) :=
  carter_frobenius (lam := q + 1) (α := q) (β := 1) hq (by ring) (by ring) hp

/-! ## 2. The electron's values and the weights of forms -/

open RH.DiracTwistor

theorem kindS_hol_two_mul (N : ℕ) : RH.GLnGalois.kindS (.hol (2 * N)) = (N : ℂ) := by
  simp only [RH.GLnGalois.kindS]
  push_cast
  ring

/-- **The electron's values around a hole without spin are the exponents at infinity of the holomorphic forms of odd weight**: with
`|k| = m + ½`, the constant `ℓ` of a bounded nonzero solution is `±N` for some `N ≥ m + 1`, and every such value occurs; `N` is
`kindS (.hol (2N))`, the exponent of a form of weight `2N + 1` in constantterm/gln's normalisation. -/
theorem electron_values_eq_exponents {w k μ : ℝ} {l : ℂ} (m : ℕ) (hk : |k| = m + 1 / 2) :
    (∃ Sm Sp : ℝ → ℂ, AngSol 0 w k μ l Sm Sp) ↔
      ∃ N : ℕ, m + 1 ≤ N ∧ (l = RH.GLnGalois.kindS (.hol (2 * N)) ∨ l = -RH.GLnGalois.kindS (.hol (2 * N))) := by
  constructor
  · rintro ⟨Sm, Sp, h⟩
    obtain ⟨n, σ, hσ, hl⟩ := constant_exact m hk h
    refine ⟨n + m + 1, by omega, ?_⟩
    rw [kindS_hol_two_mul]
    have hσ' : σ = 1 ∨ σ = -1 := by
      have : (σ - 1) * (σ + 1) = 0 := by linear_combination hσ
      rcases mul_eq_zero.1 this with h1 | h1
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hσ' with rfl | rfl
    · left
      rw [hl, hk]
      push_cast
      ring
    · right
      rw [hl, hk]
      push_cast
      ring
  · rintro ⟨N, hN, hl⟩
    rw [kindS_hol_two_mul] at hl
    have hn : ((N - m - 1 : ℕ) : ℝ) = (N : ℝ) - m - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rcases hl with hl | hl
    · obtain ⟨Sm, Sp, h⟩ := constant_taken (k := k) w μ m (N - m - 1) hk (σ := 1) (by norm_num)
      refine ⟨Sm, Sp, ?_⟩
      have e : ((1 * ((N - m - 1 : ℕ) + |k| + 1 / 2) : ℝ) : ℂ) = l := by
        rw [hl, hn, hk]
        push_cast
        ring
      rwa [e] at h
    · obtain ⟨Sm, Sp, h⟩ := constant_taken (k := k) w μ m (N - m - 1) hk (σ := -1) (by norm_num)
      refine ⟨Sm, Sp, ?_⟩
      have e : ((-1 * ((N - m - 1 : ℕ) + |k| + 1 / 2) : ℝ) : ℂ) = l := by
        rw [hl, hn, hk]
        push_cast
        ring
      rwa [e] at h

end RH.CarterHecke

#print axioms RH.CarterHecke.del_hole
#print axioms RH.CarterHecke.carter_hecke
#print axioms RH.CarterHecke.carter_frobenius
#print axioms RH.CarterHecke.carter_light_hecke
#print axioms RH.CarterHecke.carter_prime_hole
#print axioms RH.CarterHecke.electron_values_eq_exponents
