import Vendor.Whole.Jan01.PrimeTuples.ChebotarevTwisted

/-!
# The cover of the prime-tuple family: shared definitions for steps 2b and 2c

Tom, 2027-01-01: "2b+2c: the family's cover, its Frobenius lift, twisted counts as Frobenius classes at t = c".

For a finite field `k` with `Q` elements, `K = k̄` and polynomials `gᵢ ∈ k[X]`, the family `∏ᵢ (gᵢ(X) + t)` over `K(t)`
(`familyPoly`), its splitting field `M` (`familyCover`), the class of Galois elements that act as an `n`-cycle on the roots
of every factor (`cycleClass`), the twisted Frobenius counts `N_τ = #{W : ψ^*W = τW}` (`twistedCount`) and their sum over the
class (`classCount`), the geometric Frobenius `t ↦ t^Q` of the line (`frobRat`), and the two counts on the line: the `c ∈ k` with
every `gᵢ + c` irreducible (`goodCount`) and the branch points over `k` (`badCount`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeTuples

open Polynomial

variable (k : Type) [Field k] [Fintype k]

/-- `K = k̄`. -/
abbrev Kbar : Type := AlgebraicClosure k

/-- The constants `k → K(t)`. -/
abbrev constMap : k →+* RatFunc (Kbar k) :=
  (algebraMap (Kbar k) (RatFunc (Kbar k))).comp (algebraMap k (Kbar k))

/-- The `i`-th factor `gᵢ(X) + t` over `K(t)`. -/
def familyFactor {m : ℕ} (g : Fin m → k[X]) (i : Fin m) : (RatFunc (Kbar k))[X] :=
  (g i).map (constMap k) + C RatFunc.X

/-- The family `∏ᵢ (gᵢ(X) + t)` over `K(t)`. -/
def familyPoly {m : ℕ} (g : Fin m → k[X]) : (RatFunc (Kbar k))[X] :=
  ∏ i, familyFactor k g i

/-- Its splitting field over `K(t)`: the geometric cover of the line. -/
abbrev familyCover {m : ℕ} (g : Fin m → k[X]) : Type := (familyPoly k g).SplittingField

/-- `p ↦ p(X^Q)` keeps nonzero polynomials nonzero. -/
theorem expand_nonZeroDivisors (K : Type) [Field K] {Q : ℕ} (hQ : 0 < Q) :
    (nonZeroDivisors K[X]) ≤ (nonZeroDivisors K[X]).comap (expand K Q) := by
  intro p hp
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero] at *
  exact (expand_ne_zero hQ).mpr hp

/-- The geometric Frobenius of the line, `t ↦ t^Q` on `K(t)`, `Q = #k`. -/
def frobRat : RatFunc (Kbar k) →ₐ[Kbar k] RatFunc (Kbar k) :=
  RatFunc.mapAlgHom (expand (Kbar k) (Fintype.card k)) (expand_nonZeroDivisors (Kbar k) Fintype.card_pos)

theorem frobRat_X : frobRat k RatFunc.X = RatFunc.X ^ Fintype.card k := by
  have h := RatFunc.map_apply_div (expand (Kbar k) (Fintype.card k))
    (expand_nonZeroDivisors (Kbar k) (Fintype.card_pos (α := k))) X 1
  simp only [map_one, div_one, RatFunc.algebraMap_X, expand_X, map_pow] at h
  exact h

variable {k}

open Classical in
/-- The Galois elements acting as an `n`-cycle on the roots of every factor, through the enumeration `ρ`. -/
def cycleClass {m n : ℕ} {g : Fin m → k[X]} (ρ : Fin m → Fin n → familyCover k g) :
    Set (familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g) :=
  {τ | ∀ i, ∃ π : Equiv.Perm (Fin n), (∀ a, τ (ρ i a) = ρ i (π a)) ∧ π.IsCycle ∧ π.support = Finset.univ}

/-- The twisted Frobenius count `N_τ = #{W : ψ^*W = τW}`. -/
def twistedCount {m : ℕ} {g : Fin m → k[X]}
    (ψ : familyCover k g →ₐ[Kbar k] familyCover k g) (hψi : ψ.toRingHom.IsIntegral)
    (τ : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g) : ℕ :=
  Nat.card {W : AlgebraicCurve.Place (Kbar k) (familyCover k g) | W.restrictAlong ψ hψi =
    AlgebraicCurve.SemilinearAut.ofAlgAut (τ.restrictScalars (Kbar k)) • W}

open Classical in
/-- `Σ_{τ ∈ C} N_τ`. -/
def classCount {m n : ℕ} {g : Fin m → k[X]} (ρ : Fin m → Fin n → familyCover k g)
    (ψ : familyCover k g →ₐ[Kbar k] familyCover k g) (hψi : ψ.toRingHom.IsIntegral) : ℕ :=
  ∑ τ : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g,
    if τ ∈ cycleClass ρ then twistedCount ψ hψi τ else 0

open Classical in
/-- `#{c ∈ k : every gᵢ + c is irreducible}`: the prime tuples on the line. -/
def goodCount {m : ℕ} (g : Fin m → k[X]) : ℕ :=
  (Finset.univ.filter fun c : k => ∀ i, Irreducible (g i + C c)).card

open Classical in
/-- `#{c ∈ k : ∏ᵢ (gᵢ + c) has a repeated root}`: the branch points over `k`. -/
def badCount {m : ℕ} (g : Fin m → k[X]) : ℕ :=
  (Finset.univ.filter fun c : k => ¬ (∏ i, (g i + C c)).Separable).card

end RH.PrimeTuples
