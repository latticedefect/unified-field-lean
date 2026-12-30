import Vendor.Whole.Dec30.BrandtCommute.HeckeField
import Vendor.Whole.Dec29.RHPhysics.BrandtFrobenius
import Vendor.FLT.Theorems.Thm_ValuationSubring_isAlgClosed_residueField
import Vendor.FLT.Theorems.Thm_ValuationSubring_charP_residueField_of_liesOverPrime
import Vendor.FLT.Theorems.Thm_ValuationSubring_nonempty_residueField_ringEquiv_algebraicClosure_zmod_of_liesOverPrime

/-!
# One eigenform at every prime level: Hecke field, Ramanujan and the Weil roots in one statement

Tom, 2026-12-30: "join it to Ramanujan and the Weil roots in one statement".

The setting is the tree's own for the every-level theorems: a prime `p`, a valuation ring `A` of `ℚ̄` over `p`, and the residue
field `κ = A/𝔪`. The FLT tree gives what the common-eigenvector theorems ask of `κ`: it is algebraically closed
(`ValuationSubring.isAlgClosed_residueField`), of characteristic `p` (`ValuationSubring.charP_residueField_of_liesOverPrime`),
and isomorphic to `𝔽̄_p` (`…nonempty_residueField_ringEquiv_algebraicClosure_zmod_of_liesOverPrime`), so algebraic over `𝔽_p`
(`residue_isAlgebraic`).

**`eigenform_every_level`**: when `X₀(p)` has genus at least one there is a nonzero cusp vector `v` of the Brandt module and, for
every good prime `ℓ ≠ p`, a number `c ℓ` with
1. `B(ℓ) v = c ℓ · v` for all `ℓ` at once (one eigenform; `common_cusp_eigenvector`, on `ss_hecke_comm_every_level`);
2. every `c ℓ` an algebraic integer, all in one number field `K` (`hecke_field_every_level`);
3. **Weil**: a monic-type integer polynomial `P_ℓ` (the Weil polynomial of `X₀(p)` mod `ℓ`) all of whose complex roots have
   size `√ℓ`, which kills a Frobenius at `ℓ` on the `r`-power torsion of `J₀(p)`, and a root `α` of it with `c ℓ = α + ᾱ`
   (`RH.Physics.frobenius_trace_every_level`);
4. **Ramanujan**: `c ℓ` real with `(c ℓ)² ≤ 4ℓ` (from 3: `α + ᾱ = 2 Re α`, `(Re α)² ≤ |α|² = ℓ`).

**What it teaches.** At every prime level there is one object, an eigenform on the Brandt side, whose eigenvalue at each good
prime is the trace of a turn of size `√ℓ`: the two Weil roots `α`, `ᾱ` are the turn and its mirror, the eigenvalue is their
shadow, and all the shadows lie in one number field. At 167 on the golden wave that field is `ℚ(√5)`.

**Triviality check.** It is a conjunction of the named theorems on one eigenvector; what is new is that one eigenvector serves
every prime, which is the commutation proved in `EveryLevel.lean`. Not here: the identification of `K` with the classical Hecke
field of a newform, and Ramanujan's gap and Ihara roots, which `RH.ThesisCh14.graph_rh_every_level` has for the mass-weighted,
transposed step.
-/

set_option autoImplicit false

open Matrix Polynomial ModularCurve
open scoped ComplexConjugate

namespace RH.BrandtCommute

/-- **The residue field over `p` is algebraic over `𝔽_p`**: it is `𝔽̄_p`. -/
theorem residue_isAlgebraic (p : ℕ) [Fact p.Prime] (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [CharP (IsLocalRing.ResidueField A) p] :
    letI := ZMod.algebra (IsLocalRing.ResidueField A) p
    Algebra.IsAlgebraic (ZMod p) (IsLocalRing.ResidueField A) := by
  letI := ZMod.algebra (IsLocalRing.ResidueField A) p
  obtain ⟨e⟩ := ValuationSubring.nonempty_residueField_ringEquiv_algebraicClosure_zmod_of_liesOverPrime A hA
  have hf : ∀ x : ZMod p, e.symm (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) x) =
      algebraMap (ZMod p) (IsLocalRing.ResidueField A) x := fun x => by
    have : (e.symm : AlgebraicClosure (ZMod p) →+* IsLocalRing.ResidueField A).comp
        (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) = algebraMap (ZMod p) (IsLocalRing.ResidueField A) :=
      Subsingleton.elim _ _
    exact congrArg (fun f => f x) this
  exact (AlgEquiv.ofRingEquiv (f := e.symm) hf).isAlgebraic

/-- **One eigenform at every prime level: its Hecke field, Ramanujan's bound and the Weil roots of `X₀(p)` mod `ℓ`.** -/
theorem eigenform_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (h2 : 1 < Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))) :
    haveI : Fact p.Prime := ⟨hp⟩
    haveI := ValuationSubring.charP_residueField_of_liesOverPrime p A hA
    letI := ZMod.algebra (IsLocalRing.ResidueField A) p
    haveI := ValuationSubring.isAlgClosed_residueField A
    haveI := residue_isAlgebraic p A hA
    ∃ v : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℂ, v ≠ 0 ∧ ∑ x, v x = 0 ∧
      ∃ c : Good p → ℂ,
        (∀ ℓ, ((B (IsLocalRing.ResidueField A) p ℓ).map (Int.cast : ℤ → ℂ)) *ᵥ v = c ℓ • v) ∧
        (∀ ℓ, IsIntegral ℤ (c ℓ)) ∧
        (∃ K : Subalgebra ℚ ℂ, FiniteDimensional ℚ K ∧ IsField K ∧ ∀ ℓ, c ℓ ∈ K) ∧
        (∀ ℓ : Good p, ∃ (A' : ValuationSubring (AlgebraicClosure ℚ)) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
            (r : ℕ) (P : ℤ[X]),
          A'.LiesOverPrime ℓ.1 ∧ A'.IsFrobeniusAt σ ℓ.1 ∧ r.Prime ∧ r ≠ ℓ.1 ∧
          (∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt ℓ.1) ∧
          (∀ (m : ℕ) (z : JZero p), (r ^ m) • z = 0 →
            aeval (DistribSMul.toAddMonoidHom (JZero p) σ).toIntLinearMap P z = 0) ∧
          ∃ α : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot α ∧ ‖α‖ = Real.sqrt ℓ.1 ∧ c ℓ = α + conj α) ∧
        (∀ ℓ : Good p, (c ℓ).im = 0 ∧ (c ℓ).re ^ 2 ≤ 4 * ℓ.1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI := ValuationSubring.charP_residueField_of_liesOverPrime p A hA
  letI := ZMod.algebra (IsLocalRing.ResidueField A) p
  haveI := ValuationSubring.isAlgClosed_residueField A
  haveI := residue_isAlgebraic p A hA
  obtain ⟨v, hv0, hsum, c, hc, hint, K, hK⟩ := hecke_field_every_level (κ := IsLocalRing.ResidueField A) p h2
  have hc' : ∀ ℓ, ((B (IsLocalRing.ResidueField A) p ℓ).map (Int.cast : ℤ → ℂ)) *ᵥ v = c ℓ • v := fun ℓ => by
    have := hc ℓ
    simpa [BC, Matrix.toLin'_apply, RingHom.mapMatrix_apply] using this
  -- the Weil roots, one good prime at a time, on the common eigenvector
  have hweil : ∀ ℓ : Good p, ∃ (A' : ValuationSubring (AlgebraicClosure ℚ)) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (r : ℕ) (P : ℤ[X]),
      A'.LiesOverPrime ℓ.1 ∧ A'.IsFrobeniusAt σ ℓ.1 ∧ r.Prime ∧ r ≠ ℓ.1 ∧
      (∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt ℓ.1) ∧
      (∀ (m : ℕ) (z : JZero p), (r ^ m) • z = 0 →
        aeval (DistribSMul.toAddMonoidHom (JZero p) σ).toIntLinearMap P z = 0) ∧
      ∃ α : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot α ∧ ‖α‖ = Real.sqrt ℓ.1 ∧ c ℓ = α + conj α := by
    intro ℓ
    haveI : NeZero ((⟨ℓ.1, ℓ.2.1⟩ : Nat.Primes) : ℕ) := ⟨ℓ.2.1.ne_zero⟩
    obtain ⟨A', σ, r, P, h1, h2', h3, h4, h5, h6, h7⟩ :=
      RH.Physics.frobenius_trace_every_level p hp A hA ⟨ℓ.1, ℓ.2.1⟩ ℓ.2.2
        (heckeAlphaCIntegral_unconditional _ 1 ℓ.1) (heckeBetaCIntegral_unconditional _ 1 ℓ.1)
    exact ⟨A', σ, r, P, h1, h2', h3, h4, h5, h6, h7 v (c ℓ) hv0 hsum (hc' ℓ)⟩
  refine ⟨v, hv0, hsum, c, hc', hint, ⟨K, hK⟩, hweil, fun ℓ => ?_⟩
  -- Ramanujan from the Weil roots
  obtain ⟨-, -, -, -, -, -, -, -, -, -, α, -, hα, hcα⟩ := hweil ℓ
  have hs : ‖α‖ ^ 2 = (ℓ.1 : ℝ) := by rw [hα, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [Complex.sq_norm] at hs
  have hre := Complex.re_sq_le_normSq α
  rw [hcα, Complex.add_conj]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  nlinarith

end RH.BrandtCommute
