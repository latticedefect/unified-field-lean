import Vendor.Whole.Dec29.TauWeilII.TauTrace
import Vendor.Whole.Dec29.WeilFamily.JLineSums

/-!
# `TowerPointSide` on the `j`-line: the surface factor taken out

Tom, 2026-12-29: "build the universal curve for tau too". `RH.TauWeilII.TowerPointSide ℓ f x ρ p` (`TauTrace.lean`) is
the one point-count input left in the trace route to `Sym10SheafW p`:
`towerSum p N = (p^N − 1) · p^{5N} · pointSum f x ρ N` for every `N ≥ 1`. Its docstring says the factor `p^N − 1` is the
`𝔾_m`-fibre of the `(A, B)` surface over the `j`-line. `RH.WeilFamily.towerSum_eq_jLine` proves the decomposition
`towerSum p N = (p^N − 1) jGeneric + jZero + j1728`, so the input becomes a statement on the `j`-line alone:

* **`towerPointSide_iff_jLine`**: `TowerPointSide ℓ f x ρ p` iff for every `N ≥ 1`
  `(p^N − 1) jGeneric + jZero + j1728 = (p^N − 1) p^{5N} pointSum f x ρ N` in `ℚ_ℓ`;
* **`towerPointSide_at_iff_of_mod_twelve`**: at an `N` with `p^N ≡ 11 mod 12` (both special fibres supersingular), the
  `N`-th instance is `jGeneric − 2p^{5N} = p^{5N} pointSum f x ρ N`: the twisted stalk traces of `ρ` over the points of the
  `j`-line of degree dividing `N` are the generic `j`-line sum `Σ_{c ≠ 0, 4c + 27 ≠ 0} h₁₀(a(c, c), p^N)` less the two
  supersingular fibres `j = 0, 1728`, each weighing `p^{5N}` (`= −h₁₀(0, p^N)`).

Not in `Vendor.lean`: it imports the AxiomWeil port (through `TauTrace.lean`).
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Stacks.Frobenius
open RH.TowerCancellation RH.TauWeilII

universe u

namespace RH.WeilFamily

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- **`TowerPointSide` is a statement on the `j`-line**: for `p ≥ 5`,
`TowerPointSide ℓ f x ρ p ↔ ∀ N ≥ 1, (p^N − 1) jGeneric + jZero + j1728 = (p^N − 1) p^{5N} pointSum f x ρ N`. -/
theorem towerPointSide_iff_jLine {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} [ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : GeometricPoint X) {r : ℕ}
    (ρ : EtaleFundamentalGroup X x →* GL (Fin r) ℚ_[ℓ]) (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    TowerPointSide ℓ f x ρ p ↔ ∀ N, 1 ≤ N →
      (((((p : ℤ) ^ N - 1) * jGeneric p N + jZero p N + j1728 p N : ℤ)) : ℚ_[ℓ]) =
        ((p : ℚ_[ℓ]) ^ N - 1) * (p : ℚ_[ℓ]) ^ (5 * N) * pointSum ℓ f x ρ N := by
  unfold TowerPointSide
  refine forall_congr' fun N => imp_congr_right fun hN => ?_
  rw [towerSum_eq_jLine p N hp (by omega)]

/-- **At `p^N ≡ 11 mod 12`**: the `N`-th instance of `TowerPointSide` is `jGeneric − 2p^{5N} = p^{5N} pointSum`. -/
theorem towerPointSide_at_iff_of_mod_twelve {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} [ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : GeometricPoint X) {r : ℕ}
    (ρ : EtaleFundamentalGroup X x →* GL (Fin r) ℚ_[ℓ]) (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (N : ℕ) (hN : 1 ≤ N)
    (h3 : p ^ N % 3 = 2) (h4 : p ^ N % 4 = 3) :
    ((towerSum p N : ℤ) : ℚ_[ℓ]) = ((p : ℚ_[ℓ]) ^ N - 1) * (p : ℚ_[ℓ]) ^ (5 * N) * pointSum ℓ f x ρ N ↔
      ((jGeneric p N : ℤ) : ℚ_[ℓ]) - 2 * (p : ℚ_[ℓ]) ^ (5 * N) = (p : ℚ_[ℓ]) ^ (5 * N) * pointSum ℓ f x ρ N := by
  have h1 : (1 : ℕ) < p ^ N := Nat.one_lt_pow (by omega) (by have := (Fact.out : p.Prime).two_le; omega)
  have hne : (p : ℚ_[ℓ]) ^ N - 1 ≠ 0 := by
    have h : ((p ^ N - 1 : ℕ) : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rwa [Nat.cast_sub h1.le, Nat.cast_pow, Nat.cast_one] at h
  rw [towerSum_eq_jGeneric_of_mod_twelve p N hp (by omega) h3 h4]
  push_cast
  rw [show ((p : ℚ_[ℓ]) ^ N - 1) * ((jGeneric p N : ℚ_[ℓ]) - 2 * ((p : ℚ_[ℓ]) ^ N) ^ 5) =
      ((p : ℚ_[ℓ]) ^ N - 1) * ((jGeneric p N : ℚ_[ℓ]) - 2 * (p : ℚ_[ℓ]) ^ (5 * N)) by rw [← pow_mul, mul_comm N 5],
    mul_assoc, mul_right_inj' hne]

end RH.WeilFamily
