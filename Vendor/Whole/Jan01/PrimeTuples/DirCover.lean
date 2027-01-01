import Vendor.Whole.Jan01.PrimeTuples.FamilyCover

/-!
# Lines in a direction `v`: shared definitions for the prime-tuple count in every odd characteristic

Tom, 2027-01-01: "now do characteristic p ≤ n".

The count of `RH.PrimeTuples.prime_tuples_every_degree` runs along the lines `f_a + t` (the constant term moves). At `t = ∞`
all `n` roots of `f_a + t` collide, and when `p ∣ n` the inertia there is wild. Here the lines run along a fixed direction
`v ∈ k[X]`, separable of degree `n − 1`: `f_a + t·v`. At `t = ∞` the roots tend to the `n − 1` distinct roots of `v` and to one
root at infinity, so `∞` is unramified, in every characteristic.

For a finite field `k`, `K = k̄`, polynomials `gᵢ ∈ k[X]` and `v ∈ k[X]`: the family `∏ᵢ (gᵢ + t·v)` over `K(t)` (`dirPoly`), its
splitting field (`dirCover`), the class of Galois elements acting as an `n`-cycle on every block of roots (`dirCycleClass`), the
twisted Frobenius counts (`dirTwistedCount`, `dirClassCount`), the two counts on the line (`dirGoodCount`, `dirBadCount`), and
the base points of the lines (`dirLine`: the monic polynomials with no `X^{n−1}` term).
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeTuples

open Polynomial

variable (k : Type) [Field k] [Fintype k]

/-- The `i`-th factor `gᵢ(X) + t·v(X)` over `K(t)`. -/
def dirFactor {m : ℕ} (g : Fin m → k[X]) (v : k[X]) (i : Fin m) : (RatFunc (Kbar k))[X] :=
  (g i).map (constMap k) + C RatFunc.X * v.map (constMap k)

/-- The family `∏ᵢ (gᵢ + t·v)` over `K(t)`. -/
def dirPoly {m : ℕ} (g : Fin m → k[X]) (v : k[X]) : (RatFunc (Kbar k))[X] :=
  ∏ i, dirFactor k g v i

/-- Its splitting field over `K(t)`. -/
abbrev dirCover {m : ℕ} (g : Fin m → k[X]) (v : k[X]) : Type := (dirPoly k g v).SplittingField

variable {k}

open Classical in
/-- The Galois elements acting as an `n`-cycle on the roots of every factor, through the enumeration `ρ`. -/
def dirCycleClass {m n : ℕ} {g : Fin m → k[X]} {v : k[X]} (ρ : Fin m → Fin n → dirCover k g v) :
    Set (dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v) :=
  {τ | ∀ i, ∃ π : Equiv.Perm (Fin n), (∀ a, τ (ρ i a) = ρ i (π a)) ∧ π.IsCycle ∧ π.support = Finset.univ}

/-- The twisted Frobenius count `N_τ = #{W : ψ^*W = τW}`. -/
def dirTwistedCount {m : ℕ} {g : Fin m → k[X]} {v : k[X]}
    (ψ : dirCover k g v →ₐ[Kbar k] dirCover k g v) (hψi : ψ.toRingHom.IsIntegral)
    (τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v) : ℕ :=
  Nat.card {W : AlgebraicCurve.Place (Kbar k) (dirCover k g v) | W.restrictAlong ψ hψi =
    AlgebraicCurve.SemilinearAut.ofAlgAut (τ.restrictScalars (Kbar k)) • W}

open Classical in
/-- `Σ_{τ ∈ C} N_τ`. -/
def dirClassCount {m n : ℕ} {g : Fin m → k[X]} {v : k[X]} (ρ : Fin m → Fin n → dirCover k g v)
    (ψ : dirCover k g v →ₐ[Kbar k] dirCover k g v) (hψi : ψ.toRingHom.IsIntegral) : ℕ :=
  ∑ τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v,
    if τ ∈ dirCycleClass ρ then dirTwistedCount ψ hψi τ else 0

open Classical in
/-- `#{c ∈ k : every gᵢ + c·v is irreducible}`: the prime tuples on the line. -/
def dirGoodCount {m : ℕ} (g : Fin m → k[X]) (v : k[X]) : ℕ :=
  (Finset.univ.filter fun c : k => ∀ i, Irreducible (g i + C c * v)).card

open Classical in
/-- `#{c ∈ k : ∏ᵢ (gᵢ + c·v) has a repeated root}`: the branch points over `k`. -/
def dirBadCount {m : ℕ} (g : Fin m → k[X]) (v : k[X]) : ℕ :=
  (Finset.univ.filter fun c : k => ¬ (∏ i, (g i + C c * v)).Separable).card

/-- The base point of a line: `Xⁿ + Σ_{j < n−1} aⱼ Xʲ`, the monic polynomials with no `X^{n−1}` term. With `v` of degree `n − 1`,
every monic `f` of degree `n` is `dirLine n a + t·v` for exactly one `(a, t)`. -/
def dirLine {F : Type*} [Field F] (n : ℕ) (a : Fin (n - 1) → F) : F[X] :=
  X ^ n + ∑ j : Fin (n - 1), C (a j) * X ^ (j : ℕ)

end RH.PrimeTuples
