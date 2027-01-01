import Vendor.Whole.Jan01.EichlerTrace.PartD3e
import Vendor.Whole.Jan01.EichlerTrace.PartD3t

/-!
# Part D3s: the three wrappers of D3 (V1, V2, G2), all proved

* `not_hasEmbeddingConductor_of_sq_dvd` (**V1**): `p² ∣ e`, `e = (4m − s²)/f²`: no root in `O_x` has conductor `f`
  (`Λ_p` is the integral elements, so `K_p ∩ O_{x,p}` is the maximal order at `p`, whose conductor is prime to `p`).
* `false_of_split` (**V2**): `(−e/p) = 1`: no root of `X² − sX + m` in `B` at all (`B_p` is a division algebra and
  `ℚ_p(√−e)` splits).
* `embQuot_equiv` (**G2**, the local–global step): `K^× \ X_f / Λ̂^× ≃ Pic(O_e) × (ℚ_p(α₀)^× \ B_p^× / Λ_p^×)`.
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra

namespace RH.EichlerTrace.D3

variable {a b : ℚ}

/-- **V1.** When `p` divides the conductor of `O_e` nothing of conductor `f` embeds in a maximal order. -/
theorem not_hasEmbeddingConductor_of_sq_dvd (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hdef : IsDefiniteRamifiedExactlyAt a b p) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ)
    (x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) {s m : ℤ} (hs : s ^ 2 < 4 * m) {α : ℍ[ℚ, a, b]}
    (hα : α ∈ Submodule.conjByFiniteIdele Λ x) (hαd : IsQuadraticDatum s m α)
    (f e : ℕ) (hf : 0 < f) (hN : 4 * m - s ^ 2 = f * f * e) (hpe : p ^ 2 ∣ e) :
    ¬ HasEmbeddingConductor (Submodule.conjByFiniteIdele Λ x) α f :=
  not_hasEmbeddingConductor_of_sq_dvd' p hp hdef Λ hΛ x hs hα hαd f e hf hN hpe

/-- **V2.** When `p` splits in `ℚ(√−e)` nothing embeds in `B`. -/
theorem false_of_split (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    {s m : ℤ} (hs : s ^ 2 < 4 * m) {α : ℍ[ℚ, a, b]} (hαd : IsQuadraticDatum s m α)
    (f e : ℕ) (hf : 0 < f) (hN : 4 * m - s ^ 2 = f * f * e) (hsplit : eulerSym p (-(e : ℤ)) = 1) : False :=
  false_of_split' p hp hdef hs hαd f e hf hN hsplit

/-- **G2. The local–global step.** `K^× \ X_f / Λ̂^× ≃ Pic(O_e) × (K_p^× \ B_p^× / Λ_p^×)`. -/
theorem embQuot_equiv (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) {s m : ℤ} (hs : s ^ 2 < 4 * m) {α₀ : ℍ[ℚ, a, b]}
    (hα₀ : IsQuadraticDatum s m α₀) (f e : ℕ) (hf : 0 < f) (hN : 4 * m - s ^ 2 = f * f * e)
    (he4 : e % 4 = 0 ∨ e % 4 = 3) (hpe : ¬ p ^ 2 ∣ e) (hsplit : eulerSym p (-(e : ℤ)) ≠ 1)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hpv : (p : 𝓞 ℚ) ∈ v.asIdeal) :
    Nonempty (embQuot Λ α₀ f ≃ ClassGroup (quadOrder e) × localFactor Λ α₀ v) :=
  embQuot_equiv' hdef Λ hΛ hs hα₀ f e hf hN he4 hpe hsplit v hpv

end RH.EichlerTrace.D3
