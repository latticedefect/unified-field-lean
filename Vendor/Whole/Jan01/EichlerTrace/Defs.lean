import Definitions.Def_QuaternionAlgebra_Order
import Definitions.Def_QuaternionAlgebra_ReducedNorm
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Vendor.FLT.Definitions.Def_CerednikDrinfeld_ClassSetGraph
import Vendor.FLT.Definitions.Def_QuaternionAlgebra_EichlerOrder
import Vendor.Whole.Dec14.CMCorners.CMCorners

/-!
# Eichler's trace formula at prime level: the shared definitions

Design stubs, 2027-01-01 (plan: `dag/plans/2027-01-01_eichler_trace_formula.md`). Every object on the quaternion side is the
FLT tree's: `ClassSet`, `heckeKernel`, `primeHeckeSet`, `classSetHeckeMatrix`, `conjByFiniteIdele` (the left order
`O_x = B ∩ x Λ̂ x⁻¹`), `nrd`, `IsUnitOf`, `EmbeddingDatum`, `condEmbeddingCount` (FLT's optimal embeddings of conductor `f`
up to unit conjugation). The class-number side reuses `RH.CMCorners.traceRange`, `ordersOf`, `unitIndex`, and the index set
of `RH.Gross23.hurwitz12`, with Gross's local factor at `p` put on every reduced form by its content.

* `eulerSym p d`: Euler's criterion, computably (`RH.CMCorners.legendre167` at every `p`);
* `eichlerSym p e`: Gross's `{O/p}` for the order of discriminant `−e`: `1` if `p² ∣ e` (`p` divides the conductor),
  else `(−e/p)`;
* `primClassNumber e`: `h(−e)`, the primitive reduced forms of discriminant `−e`;
* `hurwitzP p N`: Gross's `H_p(N)`; `H_p(0) = (p − 1)/24`; for `N > 0` the reduced forms `(a, b, c)` of discriminant `−N`,
  weighted `1/u` (`1`, `1/2` for `a(x² + y²)`, `1/3` for `a(x² + xy + y²)`) times `(1 − {O/p})/2`, `O` the order of
  discriminant `−N/g²`, `g` the content of the form;
* `eichlerSumP p m = Σ_{s² ≤ 4m} H_p(4m − s²)` (`RH.CMCorners.eichlerSum` at every `p`);
* `normCount Λ x m = #{γ ∈ O_x : nrd γ = m}`, `unitCount O = |O^×|`;
* `grossTrace Λ m = Σ_{[x]} #{γ ∈ O_x : nrd γ = m}/|O_x^×|`, Gross's `Tr B(m)` (Gross 1987, Prop. 1.9).
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra

namespace RH.EichlerTrace

/-! ## The class-number side, computably -/

/-- Euler's criterion for `(d/p)`, computably: `0` if `p ∣ d`, `1` if `d^((p−1)/2) = 1` in `ZMod p`, else `−1`. -/
def eulerSym (p : ℕ) (d : ℤ) : ℤ :=
  if (d : ZMod p) = 0 then 0 else if (d : ZMod p) ^ ((p - 1) / 2) = 1 then 1 else -1

/-- Gross's symbol `{O/p}` of the imaginary quadratic order of discriminant `−e`: `1` when `p` divides its conductor
(`p² ∣ e`, `p` odd), else the Legendre symbol `(−e/p)`. -/
def eichlerSym (p e : ℕ) : ℤ := if p ^ 2 ∣ e then 1 else eulerSym p (-(e : ℤ))

/-- The condition of `RH.Gross23.hurwitz12` at `(a, b)`: `(a, b, (b² + N)/4a)` is a reduced form of discriminant `−N`. -/
def IsRedAt (N a : ℕ) (b : ℤ) : Prop :=
  (4 * (a : ℤ)) ∣ b ^ 2 + N ∧ (a : ℤ) ≤ (b ^ 2 + N) / (4 * a) ∧ ((a : ℤ) = (b ^ 2 + N) / (4 * a) → 0 ≤ b)

instance (N a : ℕ) (b : ℤ) : Decidable (IsRedAt N a b) := by unfold IsRedAt; infer_instance

/-- The content `gcd(a, b, c)` of the form at `(a, b)`. -/
def contentAt (N a : ℕ) (b : ℤ) : ℕ := Int.gcd a (Int.gcd b ((b ^ 2 + N) / (4 * a)))

/-- `1/u` of the form at `(a, b)`: `1/2` for `a(x² + y²)`, `1/3` for `a(x² + xy + y²)`, else `1` (`2/formAut`). -/
def invUnitAt (N a : ℕ) (b : ℤ) : ℚ :=
  if b = 0 ∧ (a : ℤ) = (b ^ 2 + N) / (4 * a) then 1 / 2
  else if b = a ∧ (a : ℤ) = (b ^ 2 + N) / (4 * a) then 1 / 3 else 1

/-- `h(−e)`: the primitive reduced forms of discriminant `−e` (the index set of `RH.Gross23.hurwitz12`). -/
def primClassNumber (e : ℕ) : ℕ :=
  ∑ a ∈ Finset.Icc 1 (Nat.sqrt e), ∑ j ∈ Finset.range (2 * a),
    if IsRedAt e a ((j : ℤ) - a + 1) ∧ contentAt e a ((j : ℤ) - a + 1) = 1 then 1 else 0

/-- **Gross's modified Hurwitz class number** `H_p(N)`: `(p − 1)/24` at `N = 0`; for `N > 0` the sum over the reduced
forms of discriminant `−N` of `1/u · (1 − {O/p})/2`, `O` the order of discriminant `−N/g²`, `g` the form's content. -/
def hurwitzP (p N : ℕ) : ℚ :=
  if N = 0 then ((p : ℚ) - 1) / 24
  else ∑ a ∈ Finset.Icc 1 (Nat.sqrt N), ∑ j ∈ Finset.range (2 * a),
    if IsRedAt N a ((j : ℤ) - a + 1) then
      invUnitAt N a ((j : ℤ) - a + 1) *
        ((1 - eichlerSym p (N / (contentAt N a ((j : ℤ) - a + 1) ^ 2))) / 2)
    else 0

/-- **Eichler's sum** `Σ_{s ∈ ℤ, s² ≤ 4m} H_p(4m − s²)`, over the tree's `RH.CMCorners.traceRange`. -/
def eichlerSumP (p m : ℕ) : ℚ :=
  ((RH.CMCorners.traceRange m).map fun s => hurwitzP p (4 * (m : ℤ) - s ^ 2).toNat).sum

/-- The conductors `f` of the orders containing an order of discriminant `−N`: `f² ∣ N`, `N/f² ≡ 0, 3 (mod 4)`. Its image
under `f ↦ N/f²` is `RH.CMCorners.ordersOf N` (`ordersOf_eq`). -/
def conductorsOf (N : ℕ) : List ℕ :=
  (List.range (N + 1)).filter fun f => 0 < f ∧ f * f ∣ N ∧ ((N / (f * f)) % 4 = 0 ∨ (N / (f * f)) % 4 = 3)

theorem ordersOf_eq (N : ℕ) : RH.CMCorners.ordersOf N = (conductorsOf N).map fun f => N / (f * f) := rfl

/-! ## The imaginary quadratic orders -/

/-- The generator of the order of discriminant `−e` in `ℂ`: `√(−e)/2` if `4 ∣ e`, `(1 + √(−e))/2` otherwise. -/
noncomputable def omegaDisc (e : ℕ) : ℂ :=
  if e % 4 = 0 then Complex.I * (Real.sqrt ((e : ℝ) / 4) : ℂ) else (1 + Complex.I * (Real.sqrt e : ℂ)) / 2

/-- The imaginary quadratic order of discriminant `−e`, as a subring of `ℂ`. -/
noncomputable def quadOrder (e : ℕ) : Subalgebra ℤ ℂ := Algebra.adjoin ℤ {omegaDisc e}

/-! ## The quaternion side: the tree's class set, norms and units -/

section Quaternion

variable {a b : ℚ}

/-- The units of an order: `|O^×|` (`IsUnitOf`, the FLT tree's). -/
noncomputable def unitCount (O : Submodule ℤ ℍ[ℚ, a, b]) : ℕ := Nat.card {u : ℍ[ℚ, a, b] // IsUnitOf O u}

/-- `#{γ ∈ O_x : nrd γ = m}`, `O_x = B ∩ x Λ̂ x⁻¹` the left order of the right ideal `B ∩ x Λ̂`. -/
noncomputable def normCount (Λ : Submodule ℤ ℍ[ℚ, a, b]) (x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (m : ℕ) : ℕ :=
  Nat.card {γ : ℍ[ℚ, a, b] // γ ∈ Submodule.conjByFiniteIdele Λ x ∧ nrd γ = (m : ℚ)}

/-- **Gross's `Tr B(m)`**: `Σ_{[x] ∈ B^× \ B̂^× / Λ̂^×} #{γ ∈ O_x : nrd γ = m} / |O_x^×|`. -/
noncomputable def grossTrace (Λ : Submodule ℤ ℍ[ℚ, a, b])
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))] (m : ℕ) : ℚ :=
  ∑ i : ClassSet (Submodule.finiteIdeleStabilizer Λ),
    (normCount Λ i.out m : ℚ) / unitCount (Submodule.conjByFiniteIdele Λ i.out)

end Quaternion

end RH.EichlerTrace
