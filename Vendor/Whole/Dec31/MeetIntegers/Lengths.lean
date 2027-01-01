import Vendor.Whole.Dec31.MeetIntegers.Scaling

/-!
# constantterm/gln's length of a loop is our period

Tom, 2026-12-31: "mine gln more", "by hand", "with context", "keep going on it".

constantterm/gln's flow (`GaussianFoundations.Flow`, `Challenge.lean` line 10684) is a group `Z` with a time `pos : Z → ℝ`, a homomorphism, and
the line `real : ℝ → Z` inside it. A subgroup `H ⊆ Z` *has length* `ℓ` (`Flow.HasLength`, line 13647) when `ℓ > 0`, some element of `H` has
time `ℓ`, and every element of `H` has time a whole multiple of `ℓ`. Their curve asks it of the stabilisers of its places
(`Curve.Arithmetic.primes`: for almost all `p`, a stabiliser of length `ℓ` with `log p = k ℓ`). In their `Base` the stabiliser at time `log p`
is sent to a Frobenius at `p` (`ModelOverPrimes.Tied.frob`, line 28896): one turn of length `log p` is the Frobenius.

The two definitions, `Flow` and `HasLength`, and their line flow `Flow.line` (line 12222) are copied here word for word, and nothing else of their
geometry: the flow is a structure, not a hypothesis, and no statement of theirs is assumed.

* **`hasLength_iff`**: on their line flow, the periods `per H` of a point of our scaling flow have length `ℓ` in their sense exactly when the
  orbit of `H` is closed with period `ℓ` in ours (`Closed`).
* **`hasLength_point_iff`**: so, by `closed_iff`, the periods of the point `x R` have a length in their sense exactly when `R = ℤ[1/p]`, and the
  length is then `log p`, with `k = 1` in their clause.

**Triviality check.** The two sides are different definitions: theirs asks for an element of time `ℓ` and whole multiples, ours that the
periods are the subgroup `ℤ ℓ`. The content is that they agree on their own line flow, so that `closed_iff` answers their clause.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers.GLnFlow

open Filter Topology

/-- constantterm/gln's flow, `GaussianFoundations.Flow` (`Challenge.lean` line 10684), word for word. -/
structure Flow : Type 1 where
  carrier : Type
  [group : Group carrier]
  [metric : MetricSpace carrier]
  [proper : ProperSpace carrier]
  [left : IsIsometricSMul carrier carrier]
  [right : IsIsometricSMul carrierᵐᵒᵖ carrier]
  pos : carrier → ℝ
  pos_mul : ∀ z z', pos (z * z') = pos z + pos z'
  abs_pos_sub_le : ∀ z z', |pos z - pos z'| ≤ dist z z'
  isCompact_ker : IsCompact {z | pos z = 0}
  real : ℝ → carrier
  real_add : ∀ s t, real (s + t) = real s * real t
  pos_real : ∀ t, pos (real t) = t
  real_comm : ∀ t z, real t * z = z * real t
  dist_real : ∀ s t, dist (real s) (real t) = |s - t|

namespace Flow

instance instCoeSortType : CoeSort Flow Type := ⟨carrier⟩

attribute [coe] carrier

attribute [instance] group metric proper left right

/-- Their line flow, `GaussianFoundations.Flow.line` (line 12222), word for word. -/
def line : Flow where
  carrier := Multiplicative ℝ
  pos := Multiplicative.toAdd
  pos_mul _ _ := rfl
  abs_pos_sub_le _ _ := le_rfl
  isCompact_ker := isCompact_singleton (x := 1)
  real := .ofAdd
  real_add _ _ := rfl
  pos_real _ := rfl
  real_comm _ _ := mul_comm ..
  dist_real _ _ := rfl

/-- Their length of a subgroup, `GaussianFoundations.Flow.HasLength` (line 13647), word for word. -/
structure HasLength {Z : Flow} (H : Subgroup Z) (ℓ : ℝ) : Prop where
  pos : 0 < ℓ
  mem : ∃ u ∈ H, Z.pos u = ℓ
  dvd : ∀ u ∈ H, ∃ n : ℤ, Z.pos u = n * ℓ

end Flow

/-- A subgroup of `ℝ`, as a subgroup of their line flow: the elements whose time lies in it. -/
def lineSub (K : AddSubgroup ℝ) : Subgroup Flow.line where
  carrier := {u | Flow.line.pos u ∈ K}
  one_mem' := K.zero_mem
  mul_mem' {a b} ha hb := by
    show Flow.line.pos (a * b) ∈ K
    rw [Flow.line.pos_mul]; exact K.add_mem ha hb
  inv_mem' {a} ha := by
    show Flow.line.pos a⁻¹ ∈ K
    have h : Flow.line.pos a⁻¹ = -Flow.line.pos a := by
      have := Flow.line.pos_mul a a⁻¹
      rw [mul_inv_cancel] at this
      have h1 : Flow.line.pos 1 = 0 := by simpa using Flow.line.pos_mul 1 1
      linarith
    rw [h]; exact K.neg_mem ha

theorem mem_lineSub {K : AddSubgroup ℝ} {u : Flow.line} : u ∈ lineSub K ↔ Flow.line.pos u ∈ K := Iff.rfl

/-- **Their length is our period.** On their line flow, the periods of `H` have length `ℓ` exactly when the orbit of `H` under our scaling
flow is closed with period `ℓ`. -/
theorem hasLength_iff (H : AddSubgroup ℝ) (ℓ : ℝ) : Flow.HasLength (lineSub (per H)) ℓ ↔ Closed H ℓ := by
  constructor
  · rintro ⟨h0, ⟨u, hu, hul⟩, hd⟩
    refine ⟨h0, le_antisymm (fun t ht => ?_) ?_⟩
    · have hpt : Flow.line.pos (Flow.line.real t) = t := Flow.line.pos_real t
      obtain ⟨n, hn⟩ := hd (Flow.line.real t) (mem_lineSub.2 (hpt ▸ ht))
      exact ⟨n, by show n • ℓ = t; rw [zsmul_eq_mul, ← hn, hpt]⟩
    · have : ℓ ∈ per H := hul ▸ mem_lineSub.1 hu
      exact AddSubgroup.zmultiples_le_of_mem this
  · rintro ⟨h0, hp⟩
    refine ⟨h0, ⟨Flow.line.real ℓ, mem_lineSub.2 ?_, Flow.line.pos_real ℓ⟩, fun u hu => ?_⟩
    · rw [Flow.line.pos_real, hp]; exact AddSubgroup.mem_zmultiples ℓ
    · have hu' := mem_lineSub.1 hu
      rw [hp] at hu'
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hu'
      exact ⟨n, by rw [← hn, zsmul_eq_mul]⟩

/-- **The points with a length in their sense.** The periods of `x R` have length `ℓ` on their line flow exactly when `R = ℤ[1/p]` and
`ℓ = log p`: their clause `log p = k ℓ` holds with `k = 1`, and by `Closed.unique` no other length. -/
theorem hasLength_point_iff {x : ℝ} (hx : x ≠ 0) (R : Subring ℚ) (ℓ : ℝ) :
    Flow.HasLength (lineSub (per (gen x R))) ℓ ↔
      ∃ (p : ℕ) (hp : p.Prime), R = away p hp ∧ ℓ = Real.log p := by
  rw [hasLength_iff, closed_iff hx]

end RH.MeetIntegers.GLnFlow
