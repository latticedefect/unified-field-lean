import Mathlib
import Vendor.Whole.Nov21.ClosedPolynomial.ExponentLadder
import Vendor.Whole.Dec14.AbsoluteShtuka.AbsoluteShtuka

/-!
# The graphs of Frobenius in OpenAI's rank proof, on the record's exponent ladder and leg modifications

OpenAI's proof of the rank equality is modelled on the constant elliptic surface `C × C` over `𝔽_p`. The graphs `Γ_i`
of the Frobenius powers `Fⁱ`, with the fibres removed, have normalized intersection `−p^{−j/2} A(pʲ)` for
`Γ_i, Γ_{i+j}`, where `A(pʲ) = αʲ + βʲ` for the Frobenius roots `α`, `β`, `αβ = p`, and `−2` on the diagonal. Over `ℤ`
the intersection is replaced by a common quotient of two restrictions mod `pᵏ`, of logarithmic index `k log p`.

This file states those three pieces on the record's objects:

* `graphNum t j`: the normalized graph numbers, `2, t, t² − 2, …`, with the paper's velocity recurrence
  `T_{j+2} = t T_{j+1} − T_j` (`graphNum_add_two`). `graphNum_eq_pw`: for `r² = ab`, `graphNum ((a + b)/r) j` is the
  record's exponent ladder `RH.ExponentLadder.pw a b j = aʲ + bʲ` divided by `rʲ`; `graphNum_frobenius`: at
  `αβ = p`, `r = √p`, these are the paper's numbers `p^{−j/2} A(pʲ)`. `graphNum_two_cos`: at `t = 2 cos θ` they are
  `2 cos (jθ)`.
* `GraphPositive t`: the form `Σ c_i c_k T_{|i−k|}` on the span of the graphs is positive semidefinite for every
  number of graphs; `graphPositive_iff`: this holds exactly when `t² ≤ 4`; `ramanujan_iff_graphPositive`: at a prime,
  `a² ≤ 4p` exactly when the graphs of `t = a/√p` are positive, so the hypothesis `ha` of the record's Lee–Yang door
  (`riemannHypothesis_of_leeYang_stages`) is graph positivity at every prime (`leeYang_ha_iff`).
* `commonQuotient p k`: the joint image of `(u, v) ↦ (u, u + pᵏ v)` in `ℤ²` (`mem_commonQuotient_iff`), of index
  `pᵏ` (`index_commonQuotient`); `commonQuotientMod` is it as a `LegModification` with one leg `p`, step down `pᵏ`,
  step up `1`, change of degree `−k log p` (`commonQuotientMod_degChange`).

On the proof path: these are the places where the rank proof's local model meets the shtuka side of the record: the
Frobenius graph numbers are the exponent ladder at the light cone `|a| = √p`, their positivity is the Ramanujan bound
the Lee–Yang door takes, and the paper's congruence of restrictions is a leg modification at `p`.
-/

set_option autoImplicit false

namespace RH.BsdRank

open RH.AbsoluteShtuka

section Graphs

variable {R : Type*} [CommRing R]

/-- The normalized graph numbers: `T₀ = 2`, `T₁ = t`, `T_{j+2} = t T_{j+1} − T_j`. -/
def graphNum (t : R) : ℕ → R
  | 0 => 2
  | 1 => t
  | (j + 2) => t * graphNum t (j + 1) - graphNum t j

@[simp] theorem graphNum_zero (t : R) : graphNum t 0 = 2 := rfl
@[simp] theorem graphNum_one (t : R) : graphNum t 1 = t := rfl

/-- **The velocity recurrence** `T_{j+2} − t T_{j+1} + T_j = 0`. -/
theorem graphNum_add_two (t : R) (j : ℕ) : graphNum t (j + 2) = t * graphNum t (j + 1) - graphNum t j := rfl

/-- The exponent ladder satisfies Newton's recurrence `p_{j+2} = (a + b) p_{j+1} − ab p_j`. -/
theorem pw_add_two (a b : R) (j : ℕ) :
    RH.ExponentLadder.pw a b (j + 2) = (a + b) * RH.ExponentLadder.pw a b (j + 1) - a * b * RH.ExponentLadder.pw a b j := by
  simp only [RH.ExponentLadder.pw]
  ring

end Graphs

/-- **The graph numbers are the exponent ladder on the light cone.** If `r² = ab`, then
`graphNum ((a + b)/r) j = (aʲ + bʲ)/rʲ`. -/
theorem graphNum_eq_pw {F : Type*} [Field F] (a b r : F) (hr : r ^ 2 = a * b) (hr0 : r ≠ 0) (j : ℕ) :
    graphNum ((a + b) / r) j = RH.ExponentLadder.pw a b j / r ^ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j, ih with
    | 0, _ => simp [RH.ExponentLadder.pw]; norm_num
    | 1, _ => simp [RH.ExponentLadder.pw]
    | j + 2, ih =>
      rw [graphNum_add_two, ih (j + 1) (by omega), ih j (by omega), pw_add_two]
      field_simp
      rw [← hr]
      ring

/-- **The paper's numbers.** For Frobenius roots `α β = p`, `graphNum ((α + β)/√p) j = p^{−j/2} (αʲ + βʲ)`: the
normalized intersection of `Γ_i` and `Γ_{i+j}`, up to sign. -/
theorem graphNum_frobenius {p : ℕ} (hp : 0 < p) {α β : ℂ} (hαβ : α * β = p) (j : ℕ) :
    graphNum ((α + β) / (Real.sqrt p : ℂ)) j = RH.ExponentLadder.pw α β j / (Real.sqrt p : ℂ) ^ j := by
  have hs : ((Real.sqrt p : ℝ) : ℂ) ^ 2 = α * β := by
    rw [hαβ, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    simp
  have h0 : ((Real.sqrt p : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hp)).ne'
  exact graphNum_eq_pw α β _ hs h0 j

/-- At `t = 2 cos θ` the graph numbers are `2 cos (jθ)`. -/
theorem graphNum_two_cos (θ : ℝ) (j : ℕ) : graphNum (2 * Real.cos θ) j = 2 * Real.cos (j * θ) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j, ih with
    | 0, _ => simp
    | 1, _ => simp
    | j + 2, ih =>
      rw [graphNum_add_two, ih (j + 1) (by omega), ih j (by omega)]
      have e1 : ((j + 2 : ℕ) : ℝ) * θ = ((j + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have e2 : (j : ℝ) * θ = ((j + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [e1, e2, Real.cos_add, Real.cos_sub]
      ring

/-- **Positivity of the graphs.** For every number `M` of graphs and every real coefficients, the form
`Σ_{i,k} c_i c_k T_{|i−k|}` is non-negative. -/
def GraphPositive (t : ℝ) : Prop :=
  ∀ (M : ℕ) (c : Fin M → ℝ), 0 ≤ ∑ i, ∑ k, c i * c k * graphNum t (Int.natAbs ((i : ℤ) - k))

/-- **Weil's positivity is the bound `t² ≤ 4`.** Two graphs already force it; conversely at `t = 2 cos θ` the form is
`2 ((Σ cᵢ cos iθ)² + (Σ cᵢ sin iθ)²)`. -/
theorem graphPositive_iff (t : ℝ) : GraphPositive t ↔ t ^ 2 ≤ 4 := by
  constructor
  · intro h
    have h1 := h 2 ![1, 1]
    have h2 := h 2 ![1, -1]
    simp [Fin.sum_univ_two] at h1 h2
    nlinarith
  · intro ht M c
    have hle : |t / 2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (t + 2), sq_nonneg (t - 2)]
    set θ := Real.arccos (t / 2) with hθ
    have htθ : t = 2 * Real.cos θ := by
      rw [hθ, Real.cos_arccos (abs_le.1 hle).1 (abs_le.1 hle).2]; ring
    have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
    have key : ∀ i k : Fin M, c i * c k * graphNum t (Int.natAbs ((i : ℤ) - k)) =
        2 * ((c i * Real.cos ((i : ℕ) * θ)) * (c k * Real.cos ((k : ℕ) * θ)) +
          (c i * Real.sin ((i : ℕ) * θ)) * (c k * Real.sin ((k : ℕ) * θ))) := by
      intro i k
      rw [htθ, graphNum_two_cos]
      have habs : ((Int.natAbs ((i : ℤ) - k) : ℕ) : ℝ) * θ = |((i : ℕ) : ℝ) * θ - ((k : ℕ) : ℝ) * θ| := by
        rw [Nat.cast_natAbs, Int.cast_abs, ← sub_mul, abs_mul, abs_of_nonneg hθ0]
        push_cast
        ring_nf
      rw [habs, Real.cos_abs, Real.cos_sub]
      ring
    set f : Fin M → ℝ := fun i => c i * Real.cos ((i : ℕ) * θ)
    set g : Fin M → ℝ := fun i => c i * Real.sin ((i : ℕ) * θ)
    have hsum : ∑ i, ∑ k, c i * c k * graphNum t (Int.natAbs ((i : ℤ) - k)) =
        2 * ((∑ i, f i) * (∑ k, f k) + (∑ i, g i) * (∑ k, g k)) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => key i k
    rw [hsum]
    have := mul_self_nonneg (∑ i, f i)
    have := mul_self_nonneg (∑ i, g i)
    linarith

/-- **The Ramanujan bound at a prime is positivity of its Frobenius graphs:** `a² ≤ 4p ↔ GraphPositive (a/√p)`. -/
theorem ramanujan_iff_graphPositive {p : ℕ} (hp : 0 < p) (a : ℝ) :
    a ^ 2 ≤ 4 * p ↔ GraphPositive (a / Real.sqrt p) := by
  rw [graphPositive_iff, div_pow, Real.sq_sqrt (by positivity)]
  have : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_iff₀ this]

/-- **The hypothesis of the record's Lee–Yang door is graph positivity at every prime.** The `ha` of
`riemannHypothesis_of_leeYang_stages`, `∀ p, p.Prime → a p ^ 2 ≤ 4p`, holds exactly when the Frobenius graphs of
`a p / √p` are positive at every prime. -/
theorem leeYang_ha_iff (a : ℕ → ℝ) :
    (∀ p, p.Prime → a p ^ 2 ≤ 4 * p) ↔ ∀ p, p.Prime → GraphPositive (a p / Real.sqrt p) :=
  forall_congr' fun p => imp_congr_right fun hp => ramanujan_iff_graphPositive hp.pos (a p)

section CommonQuotient

/-- `(x, y) ↦ y − x mod pᵏ`. -/
def diffMod (p k : ℕ) : ℤ × ℤ →+ ZMod (p ^ k) where
  toFun z := ((z.2 - z.1 : ℤ) : ZMod (p ^ k))
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring

/-- **The common quotient** of the restrictions `u` and `u + pᵏ v`: pairs that agree mod `pᵏ`. -/
def commonQuotient (p k : ℕ) : AddSubgroup (ℤ × ℤ) := (diffMod p k).ker

/-- It is the joint image of `(u, v) ↦ (u, u + pᵏ v)`. -/
theorem mem_commonQuotient_iff (p k : ℕ) (z : ℤ × ℤ) :
    z ∈ commonQuotient p k ↔ ∃ u v : ℤ, z = (u, u + (p : ℤ) ^ k * v) := by
  rw [commonQuotient, AddMonoidHom.mem_ker]
  change ((z.2 - z.1 : ℤ) : ZMod (p ^ k)) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨z.1, v, Prod.ext rfl (by linarith)⟩
  · rintro ⟨u, v, rfl⟩
    exact ⟨v, by ring⟩

theorem diffMod_surjective (p k : ℕ) : Function.Surjective (diffMod p k) := by
  intro x
  refine ⟨(0, (x.cast : ℤ)), ?_⟩
  change (((x.cast : ℤ) - 0 : ℤ) : ZMod (p ^ k)) = x
  simp

/-- **Its index is `pᵏ`:** logarithmic index `k log p`. -/
theorem index_commonQuotient {p : ℕ} (hp : 0 < p) (k : ℕ) : (commonQuotient p k).index = p ^ k := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne'⟩
  rw [commonQuotient, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 (diffMod_surjective p k),
    AddSubgroup.card_top, Nat.card_zmod]

/-- **The common quotient as a leg modification** with the one leg `p`: `L = ℤ²`, `L'` the common quotient. -/
noncomputable def commonQuotientMod {p : ℕ} (hp : p.Prime) (k : ℕ) : LegModification (ℤ × ℤ) where
  L := ⊤
  L' := commonQuotient p k
  legs := {p}
  legs_prime := by simpa using hp
  down_ne_zero := by
    rw [top_inf_eq, AddSubgroup.relIndex_top_right, index_commonQuotient hp.pos]
    exact pow_ne_zero _ hp.ne_zero
  up_ne_zero := by rw [top_inf_eq, AddSubgroup.relIndex_self]; exact one_ne_zero
  down_legs := by
    rw [top_inf_eq, AddSubgroup.relIndex_top_right, index_commonQuotient hp.pos]
    intro q hq
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at hq
    · rw [Nat.primeFactors_pow _ h0.ne', hp.primeFactors] at hq
      exact hq
  up_legs := by rw [top_inf_eq, AddSubgroup.relIndex_self]; simp

theorem commonQuotientMod_down {p : ℕ} (hp : p.Prime) (k : ℕ) : (commonQuotientMod hp k).down = p ^ k := by
  change (⊤ ⊓ commonQuotient p k).relIndex ⊤ = p ^ k
  rw [top_inf_eq, AddSubgroup.relIndex_top_right, index_commonQuotient hp.pos]

theorem commonQuotientMod_up {p : ℕ} (hp : p.Prime) (k : ℕ) : (commonQuotientMod hp k).up = 1 := by
  change (⊤ ⊓ commonQuotient p k).relIndex (commonQuotient p k) = 1
  rw [top_inf_eq, AddSubgroup.relIndex_self]

/-- **The change of degree is `−k log p`:** the paper's logarithmic index of the common quotient, with sign. -/
theorem commonQuotientMod_degChange {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (commonQuotientMod hp k).degChange = -(k * Real.log p) := by
  rw [LegModification.degChange, commonQuotientMod_down, commonQuotientMod_up]
  push_cast
  rw [Real.log_one, Real.log_pow]
  ring

end CommonQuotient

end RH.BsdRank
