import Vendor.Whole.Jan01.EichlerTrace.PartD3h
import Vendor.Whole.Jan01.EichlerTrace.PartD3u
import Vendor.Whole.Jan01.EichlerTrace.PartD3v6

/-!
# Part D3t: the local–global step from existence, transitivity and the idelic Picard group

`embQuot_equiv'`: `K^× \ X_f / Λ̂^× ≃ Pic(O_e) × T` (fibration of `PartD3f`). Transitivity is `PartD3h`'s
`exists_eq_mul_mul_of_tau_eq'`. `exists_mem_condSet_tau` is `PartD3u`'s `exists_mem_condSet_tau'`, `picQuot_equiv` is `PartD3v6`'s `picQuot_equiv'`.
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele

namespace RH.EichlerTrace.D3

variable {a b : ℚ}

local notation "𝔸H" => ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ

section Statements

variable {p : ℕ} [Fact p.Prime] (hdef : IsDefiniteRamifiedExactlyAt a b p)
  (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) {s m : ℤ} (hs : s ^ 2 < 4 * m) {α₀ : ℍ[ℚ, a, b]}
  (hα₀ : IsQuadraticDatum s m α₀) (f e : ℕ) (hf : 0 < f) (hN : 4 * m - s ^ 2 = f * f * e)
  (he4 : e % 4 = 0 ∨ e % 4 = 3) (hpe : ¬ p ^ 2 ∣ e) (hsplit : eulerSym p (-(e : ℤ)) ≠ 1)
  (v : HeightOneSpectrum (𝓞 ℚ)) (hpv : (p : 𝓞 ℚ) ∈ v.asIdeal)

include hdef hΛ hs hα₀ hf hN he4 hpe hsplit hpv in
/-- **Existence.** Every local type at `p` carries an optimal embedding of conductor `f`.

Plan (not yet written). Let `t₀ = e % 2`, `r = (s − f t₀)/2` and `α = (α₀ − r)/f`, a root of `X² − t₀X + (t₀ + e)/4`
(the inverse of `isQuadraticDatum_rescale`); `K ∩ O = ℤ + ℤα` is the wanted condition (`mem_span_gen_of_conductor`).
Build `x` place by place and glue with `exists_unit_of_local`:
* at `v`: `x_v = Quotient.out t` (so `τ x = t`);
* at `w ∤ p` with `α ⊗ 1 ∈ Λ_w` and `w ∤ e` (almost all `w`, `Submodule.eventually_finiteAdeleEvalAt_mem_localBox`):
  `x_w = 1`; optimality from `RH.OggTheorem.hasUnitColPair_of_disc` + `mem_of_smul_add_smul_mem` (trace/det by
  `trace_det_of_sq`);
* at the other `w ∤ p`: with FLT's splitting `φ`, `H = φ(α ⊗ 1)`, `P = colPair H v` (`v ∈ {e₁, e₂, e₁+e₂}`,
  `det P ≠ 0` as `H` is not scalar), `x_w = φ⁻¹ P`: then `P⁻¹ H P = [[0, −n],[1, t₀]]` (since `H² = t₀H − n`), integral,
  and `s + t' P⁻¹HP` integral reads `s, t' ∈ ℤ_w` off its first column.
Then `α ∈ O_x` (at `v`: `nrd α ∈ ℤ` and FLT's `mem_localBox_iff_nrd_mem_adicCompletionIntegers_of_forall_isUnit`, with
D2a for the conjugation), and `u + vα ∈ O_x` forces `u, v ∈ ℤ_w` at every `w` (at `v`: `4 nrd = (2u + v t₀)² + e v²`
with `p² ∤ e`, `(−e/p) ≠ 1` forces `u, v ∈ ℤ_(p)`), hence `u, v ∈ ℤ`
(`HeightOneSpectrum.mem_integers_of_valuation_le_one`); this is `HasEmbeddingConductor O_x α₀ f`. -/
theorem exists_mem_condSet_tau (t : localFactor Λ α₀ v) :
    ∃ x ∈ condSet Λ α₀ f, tau Λ hΛ.isOrder α₀ v x = t := by
  exact RH.EichlerTrace.D3.exists_mem_condSet_tau' hdef Λ hΛ hs hα₀ f e hf hN he4 hpe hsplit v hpv t

include hdef hs hα₀ hf hN he4 hpe hsplit hpv in
/-- **Transitivity.** Two optimal embeddings of the same type at `p` differ by `Ẑ` on the left, `Λ̂^×` on the right. -/
theorem exists_eq_mul_mul_of_tau_eq {x y : (𝔸H)ˣ} (hx : x ∈ condSet Λ α₀ f) (hy : y ∈ condSet Λ α₀ f)
    (hxy : tau Λ hΛ.isOrder α₀ v x = tau Λ hΛ.isOrder α₀ v y) :
    ∃ z ∈ Zc α₀, ∃ u ∈ Submodule.finiteIdeleStabilizer Λ, y = z * x * u := by
  exact exists_eq_mul_mul_of_tau_eq' hdef Λ hΛ hs hα₀ f hf hN v hpv hx hy hxy

include hdef hΛ hs hα₀ hf hN he4 hpe hsplit in
/-- **The idelic Picard group.** `K^× \ Ẑ / (Ẑ ∩ x Λ̂^× x⁻¹) ≃ Pic(O_e)` for `x ∈ X_f`.

Plan (not yet written). With `α` as in `exists_mem_condSet_tau`, `S = ℤ[α] ≅ quadOrder e` (`α ↦ omegaDisc e` or its
conjugate; both are roots of `X² − t₀X + (t₀+e)/4`). `Ẑ = (K ⊗ 𝔸_f)^×` (centraliser: coordinates as in
`D2.exists_nrd_eq_of_commute`, over `𝔸_f`), and `Ẑ ∩ x Λ̂^× x⁻¹ = Ŝ^×` by `local_optimal` (PartD3h) at `w ∤ p` and the
`p`-adic computation of `exists_mem_condSet_tau` at `v`. Send `z ∈ Ẑ` to the lattice `𝔞_z = K ∩ z Ŝ`
(`{κ : ∀ w, z_w⁻¹ κ ∈ S_w}`), an invertible fractional ideal of `S` (locally principal; `𝔞_z 𝔞_{z⁻¹} = S` checked place
by place as in `PartD3h`); `z ↦ [𝔞_z]` is a surjective homomorphism `Ẑ → ClassGroup S` (every invertible ideal of
`S` is locally principal, Mathlib's `Submodule.IsPrincipal` over the local rings `S_w`) with kernel `K^× Ŝ^×`; transport
along `S ≃+* quadOrder e` to Mathlib's `ClassGroup (quadOrder e)`. -/
theorem picQuot_equiv {x : (𝔸H)ˣ} (hx : x ∈ condSet Λ α₀ f) :
    Nonempty (picQuot Λ α₀ x ≃ ClassGroup (quadOrder e)) := by
  exact RH.EichlerTrace.D3.picQuot_equiv' hdef Λ hΛ hs hα₀ f e hf hN he4 hpe hsplit hx

end Statements

/-! ## The local–global step from the three statements -/

/-- **G2.** `K^× \ X_f / Λ̂^× ≃ Pic(O_e) × (ℚ_p(α₀)^× \ B_p^× / Λ_p^×)`. -/
theorem embQuot_equiv' {p : ℕ} [Fact p.Prime] (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) {s m : ℤ} (hs : s ^ 2 < 4 * m) {α₀ : ℍ[ℚ, a, b]}
    (hα₀ : IsQuadraticDatum s m α₀) (f e : ℕ) (hf : 0 < f) (hN : 4 * m - s ^ 2 = f * f * e)
    (he4 : e % 4 = 0 ∨ e % 4 = 3) (hpe : ¬ p ^ 2 ∣ e) (hsplit : eulerSym p (-(e : ℤ)) ≠ 1)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hpv : (p : 𝓞 ℚ) ∈ v.asIdeal) :
    Nonempty (embQuot Λ α₀ f ≃ ClassGroup (quadOrder e) × localFactor Λ α₀ v) := by
  choose xt hX hXt using exists_mem_condSet_tau hdef Λ hΛ hs hα₀ f e hf hN he4 hpe hsplit v hpv
  have E : ∀ t, picQuot Λ α₀ (xt t) ≃ ClassGroup (quadOrder e) := fun t =>
    (picQuot_equiv hdef Λ hΛ hs hα₀ f e hf hN he4 hpe hsplit (hX t)).some
  have htrans : ∀ x y : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ, x ∈ condSet Λ α₀ f → y ∈ condSet Λ α₀ f →
      tau Λ hΛ.isOrder α₀ v x = tau Λ hΛ.isOrder α₀ v y →
        ∃ z ∈ Zc α₀, ∃ u ∈ Submodule.finiteIdeleStabilizer Λ, y = z * x * u :=
    fun x y hx hy hxy => exists_eq_mul_mul_of_tau_eq hdef Λ hΛ hs hα₀ f e hf hN he4 hpe hsplit v hpv hx hy hxy
  let F := Equiv.ofBijective (fibreMap Λ α₀ v f xt hX)
    ⟨fun tc tc' h => fibreMap_injective Λ hΛ.isOrder α₀ v f xt hX hXt tc tc' h,
      fibreMap_surjective Λ hΛ.isOrder α₀ v f xt hX hXt htrans⟩
  exact ⟨F.symm.trans ((Equiv.sigmaCongrRight E).trans ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _)))⟩


end RH.EichlerTrace.D3
