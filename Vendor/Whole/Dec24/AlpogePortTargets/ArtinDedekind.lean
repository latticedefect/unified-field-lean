import AlpogeZeros.Statements.ArtinHolomorphyProved
import AlpogeZeros.Statements.DedekindConjectureProvedC
import AlpogeZeros.Statements.DedekindConjectureProvedE
import Vendor.Whole.Dec13.AlpogeStatements.ArtinHolomorphy
import Vendor.Whole.Dec13.AlpogeStatements.DedekindConjecture
import Vendor.Whole.Dec13.AlpogeStatements.Compare

/-!
# Alpöge's proofs of Artin holomorphy and Dedekind's conjecture (project-zeros) on the tree's statements

project-zeros proves three more targets in the port `Ports/AlpogeZeros`: `ArtinHolomorphy.Statement` (`w897157`),
`DedekindConjecture.Quotient` (`w257247.w765667`) and `DedekindConjecture.Compositum` (`w638770.w765667`). The tree
states each word for word under `Alpoge` (`Vendor/Whole/Dec13/AlpogeStatements`). Here:

- `artin_statement_eq`, `quotient_statement_eq`, `compositum_statement_eq`: each pair is one proposition (`rfl`).
- `artinHolomorphy`, `quotient`, `compositum`, `dedekindConjecture`: the tree's statements, by the port's proofs.
- `continuation_mul_quotient`, `zero_of_zero_base`: for `K/k`, the entire quotient of Dedekind's conjecture carries every
  entire continuation of `(s − 1) ζ_k` to every one of `(s − 1) ζ_K`, so each zero of the first is a zero of the second.
- `continuation_mul_compositum`, `zero_of_zero_compositum`: the same for the compositum form,
  `(s − 1)² ζ_K ζ_M` into `(s − 1)² ζ_{K ⊔ M} ζ_{K ⊓ M}`.

The continuations are the objects of the ERH statements (`Alpoge.ExtendedRiemannHypothesis.Statement`, OpenAI's
`CriticalLine`); the identity theorem is `RH.AlpogeStatements.eq_of_eq_on_re_gt_one`.
-/

set_option autoImplicit false

namespace RH.AlpogePortTargets

open NumberField

/-! ## The statements -/

/-- project-zeros' `ArtinHolomorphy.Statement` is the tree's `Alpoge.ArtinHolomorphy.Statement`. On the proof path: it lets
project-zeros' proof stand for the hypothesis the tree's Artin doors take. -/
theorem artin_statement_eq : _root_.ArtinHolomorphy.Statement = Alpoge.ArtinHolomorphy.Statement :=
  rfl

/-- project-zeros' `DedekindConjecture.Quotient` is the tree's `Alpoge.DedekindConjecture.Quotient`. -/
theorem quotient_statement_eq : _root_.DedekindConjecture.Quotient = Alpoge.DedekindConjecture.Quotient :=
  rfl

/-- project-zeros' `DedekindConjecture.Compositum` is the tree's `Alpoge.DedekindConjecture.Compositum`. -/
theorem compositum_statement_eq : _root_.DedekindConjecture.Compositum = Alpoge.DedekindConjecture.Compositum :=
  rfl

/-- **Artin holomorphy.** For every Galois extension `L/K` of number fields and every irreducible representation of
`Gal(L/K)` on a nonzero finite-dimensional complex space, not trivial, every choice of its Euler factors has an entire
`f` equal to their Euler product on `Re s > 1`, by project-zeros' proof. On the proof path: the input of the tree's Artin
doors. -/
theorem artinHolomorphy : Alpoge.ArtinHolomorphy.Statement :=
  artin_statement_eq ▸ w897157

/-- **Dedekind's conjecture, the quotient form.** For number fields `k ⊆ K` there is an entire `g` with
`g s · ζ_k(s) = ζ_K(s)` on `Re s > 1`, by project-zeros' proof. On the proof path: the input of
`continuation_mul_quotient`. -/
theorem quotient : Alpoge.DedekindConjecture.Quotient :=
  quotient_statement_eq ▸ w257247.w765667

/-- **Dedekind's conjecture, the compositum form.** For number fields `K, M` in the algebraic closure of `ℚ` there is an
entire `g` with `g s · ζ_K(s) ζ_M(s) = ζ_{K ⊔ M}(s) ζ_{K ⊓ M}(s)` on `Re s > 1`, by project-zeros' proof. On the proof
path: the input of `continuation_mul_compositum`. -/
theorem compositum : Alpoge.DedekindConjecture.Compositum :=
  compositum_statement_eq ▸ w638770.w765667

/-- `Alpoge.DedekindConjecture.Statement`, the quotient and compositum forms together. -/
theorem dedekindConjecture : Alpoge.DedekindConjecture.Statement :=
  ⟨quotient, compositum⟩

/-! ## On the continuations of `(s − 1) ζ` -/

/-- For number fields `k ⊆ K` and entire `Z_k`, `Z_K` with `Z_k(s) = (s − 1) ζ_k(s)` and `Z_K(s) = (s − 1) ζ_K(s)` on
`Re s > 1`, there is an entire `g` with `g · Z_k = Z_K` on all of `ℂ`. On the proof path: Dedekind's quotient carried by
the identity theorem to the continuations whose zeros the ERH statements place. -/
theorem continuation_mul_quotient (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    {Zk ZK : ℂ → ℂ} (hk : Differentiable ℂ Zk) (hkeq : ∀ s : ℂ, 1 < s.re → Zk s = (s - 1) * dedekindZeta k s)
    (hK : Differentiable ℂ ZK) (hKeq : ∀ s : ℂ, 1 < s.re → ZK s = (s - 1) * dedekindZeta K s) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, g s * Zk s = ZK s := by
  obtain ⟨g, hg, hq⟩ := quotient k K
  refine ⟨g, hg, fun s => ?_⟩
  have h := RH.AlpogeStatements.eq_of_eq_on_re_gt_one (hg.mul hk) hK fun t ht => by
    show g t * Zk t = ZK t
    rw [hkeq t ht, hKeq t ht, ← hq t ht]
    ring
  exact congrFun h s

/-- For number fields `k ⊆ K`, every zero of an entire continuation of `(s − 1) ζ_k` is a zero of every entire
continuation of `(s − 1) ζ_K`. On the proof path: the zeros of the base field's zeta function are among those of the
extension's. -/
theorem zero_of_zero_base (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    {Zk ZK : ℂ → ℂ} (hk : Differentiable ℂ Zk) (hkeq : ∀ s : ℂ, 1 < s.re → Zk s = (s - 1) * dedekindZeta k s)
    (hK : Differentiable ℂ ZK) (hKeq : ∀ s : ℂ, 1 < s.re → ZK s = (s - 1) * dedekindZeta K s)
    {s : ℂ} (hs : Zk s = 0) : ZK s = 0 := by
  obtain ⟨g, -, h⟩ := continuation_mul_quotient k K hk hkeq hK hKeq
  rw [← h s, hs, mul_zero]

/-- For number fields `K, M` in the algebraic closure of `ℚ` and entire continuations `Z_K, Z_M, Z_⊔, Z_⊓` of
`(s − 1) ζ` of `K`, `M`, `K ⊔ M`, `K ⊓ M`, there is an entire `g` with `g · Z_K Z_M = Z_⊔ Z_⊓` on all of `ℂ`. On the
proof path: Dedekind's compositum form carried by the identity theorem to the continuations. -/
theorem continuation_mul_compositum (K M : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField M]
    [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)] {ZK ZM ZS ZI : ℂ → ℂ}
    (hK : Differentiable ℂ ZK) (hKeq : ∀ s : ℂ, 1 < s.re → ZK s = (s - 1) * dedekindZeta K s)
    (hM : Differentiable ℂ ZM) (hMeq : ∀ s : ℂ, 1 < s.re → ZM s = (s - 1) * dedekindZeta M s)
    (hS : Differentiable ℂ ZS) (hSeq : ∀ s : ℂ, 1 < s.re → ZS s = (s - 1) * dedekindZeta ↥(K ⊔ M) s)
    (hI : Differentiable ℂ ZI) (hIeq : ∀ s : ℂ, 1 < s.re → ZI s = (s - 1) * dedekindZeta ↥(K ⊓ M) s) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, g s * (ZK s * ZM s) = ZS s * ZI s := by
  obtain ⟨g, hg, hq⟩ := compositum K M
  refine ⟨g, hg, fun s => ?_⟩
  have h := RH.AlpogeStatements.eq_of_eq_on_re_gt_one (hg.mul (hK.mul hM)) (hS.mul hI) fun t ht => by
    show g t * (ZK t * ZM t) = ZS t * ZI t
    rw [hKeq t ht, hMeq t ht, hSeq t ht, hIeq t ht]
    have := hq t ht
    linear_combination (t - 1) ^ 2 * this
  exact congrFun h s

/-- For number fields `K, M` in the algebraic closure of `ℚ`, every zero of `Z_K Z_M` is a zero of `Z_⊔ Z_⊓`, for any
entire continuations of `(s − 1) ζ` of `K`, `M`, `K ⊔ M`, `K ⊓ M`. On the proof path: the zeros of `ζ_K ζ_M` are among
those of `ζ_{K ⊔ M} ζ_{K ⊓ M}`. -/
theorem zero_of_zero_compositum (K M : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField M]
    [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)] {ZK ZM ZS ZI : ℂ → ℂ}
    (hK : Differentiable ℂ ZK) (hKeq : ∀ s : ℂ, 1 < s.re → ZK s = (s - 1) * dedekindZeta K s)
    (hM : Differentiable ℂ ZM) (hMeq : ∀ s : ℂ, 1 < s.re → ZM s = (s - 1) * dedekindZeta M s)
    (hS : Differentiable ℂ ZS) (hSeq : ∀ s : ℂ, 1 < s.re → ZS s = (s - 1) * dedekindZeta ↥(K ⊔ M) s)
    (hI : Differentiable ℂ ZI) (hIeq : ∀ s : ℂ, 1 < s.re → ZI s = (s - 1) * dedekindZeta ↥(K ⊓ M) s)
    {s : ℂ} (hs : ZK s * ZM s = 0) : ZS s * ZI s = 0 := by
  obtain ⟨g, -, h⟩ := continuation_mul_compositum K M hK hKeq hM hMeq hS hSeq hI hIeq
  rw [← h s, hs, mul_zero]

end RH.AlpogePortTargets
