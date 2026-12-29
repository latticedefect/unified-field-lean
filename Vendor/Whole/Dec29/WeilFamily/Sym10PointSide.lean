import Vendor.Whole.Dec29.WeilFamily.FibreFrobeniusTrace
import Vendor.Whole.Dec29.TauWeilII.TauTrace

/-!
# The `Sym¹⁰` point side of `τ`'s monodromy on `U`

Tom, 2026-12-29: "build the universal curve for tau too".

`TauTrace.lean`'s `pointSum ℓ f x ρ N = Σ_{deg y ∣ N} deg y · Tr(ρ(F_y)^{N/deg y})` is the point side of the port's trace
formula (`pointSum_eq_alternating`). For the monodromy `σ : π₁(U, x̄) → GL₂(ℚ_ℓ)` of the universal curve, `Sym¹⁰ σ` has
character `χ₁₀(g) = h₁₀(Tr σ(g), det σ(g))` (`symTraceR 10`, the recursion of `RH.LefschetzTau.symTrace` over any
commutative ring). Here:

* `trace_pow_fin_two`: `Tr(M^m) = s_m(Tr M, det M)` for `2 × 2` matrices (`RH.TowerCancellation.powSum`, Cayley–Hamilton);
* **`sym10Char_frobenius_pow`**: given `Tr σ(F_y) = a_{E_y}` and `det σ(F_y) = q_y = #κ(y)`,
  `χ₁₀(F_y^m) = h₁₀(s_m(a_{E_y}, q_y), q_y^m)`;
* **`pointSum_eq_sym10PointSum`**: for any `ρ` with character `χ₁₀` of `σ`, `pointSum ℓ (UToSpec (ZMod p)) x ρ N` is the
  `Sym¹⁰` point sum of `σ`;
* `TowerPointOrbits p ℓ N` (named, a point count on `U` with no cohomology): `towerSum p N` is
  `Σ_{deg y ∣ N} deg y · h₁₀(s_{N/deg y}(a_{E_y}, q_y), q_y^{N/deg y})`, the sum over `(A, B) ∈ 𝔽_{p^N}²`, `4A³ + 27B² ≠ 0`,
  regrouped by closed points (the port's `finsum_fieldValuedPoints_eq_sum`) with `a` over `𝔽_{p^N}` the power sum of the
  roots of `E_y` (`curveRoots_count`);
* **`towerSum_eq_pointSum_sym10`**: with Frobenius traces and determinants of `σ` and `TowerPointOrbits`,
  `towerSum p N = pointSum ℓ (UToSpec (ZMod p)) x ρ N`: the point side of the trace formula on `U` for `Sym¹⁰ σ`.

Not in `Vendor.lean`: it imports the AxiomWeil port.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Stacks.Frobenius
open RH.TowerCancellation RH.LefschetzTau

namespace RH.WeilFamily

/-! ## `h_k` and power sums over a commutative ring -/

section Algebra

variable {R : Type*} [CommRing R]

/-- `h_k(a, q)`, the `Sym^k` character as a function of trace and determinant, over any commutative ring: the recursion
of `RH.LefschetzTau.symTrace`. -/
def symTraceR : ℕ → R → R → R
  | 0, _, _ => 1
  | 1, a, _ => a
  | k + 2, a, q => a * symTraceR (k + 1) a q - q * symTraceR k a q

/-- `symTraceR` at integers is the cast of `symTrace`. -/
theorem symTraceR_intCast (a q : ℤ) : ∀ k, symTraceR k (a : R) (q : R) = (symTrace k a q : R)
  | 0 => by simp [symTraceR, symTrace]
  | 1 => by simp [symTraceR, symTrace]
  | k + 2 => by
    rw [symTraceR, symTraceR_intCast a q (k + 1), symTraceR_intCast a q k, symTrace]
    push_cast
    ring

/-- **`Tr(M^m) = s_m(Tr M, det M)`** for `2 × 2` matrices (Cayley–Hamilton). -/
theorem trace_pow_fin_two [Nontrivial R] (M : Matrix (Fin 2) (Fin 2) R) (t P : ℤ) (ht : M.trace = t) (hP : M.det = P) :
    ∀ m, (M ^ m).trace = (powSum t P m : R)
  | 0 => by simp [powSum, Matrix.trace_fin_two]
  | 1 => by simp [powSum, ht]
  | m + 2 => by
    have hCH : M ^ 2 = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
      have h := Matrix.aeval_self_charpoly M
      rw [Matrix.charpoly_fin_two] at h
      simp only [map_add, map_sub, map_mul, Polynomial.aeval_X_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one] at h
      rw [← sub_eq_zero, ← h]
      simp only [smul_mul_assoc, one_mul, Matrix.trace, Matrix.det_fin_two]
      abel
    have hstep : M ^ (m + 2) = M.trace • M ^ (m + 1) - M.det • M ^ m := by
      rw [show m + 2 = m + 2 from rfl, pow_add, hCH, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, pow_succ]
    rw [hstep, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, trace_pow_fin_two M t P ht hP (m + 1),
      trace_pow_fin_two M t P ht hP m, ht, hP, powSum]
    push_cast
    simp [smul_eq_mul]

end Algebra

/-! ## The `Sym¹⁰` character of `σ` at Frobenius powers -/

section Sym10

variable (p : ℕ) [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime] (x : GeometricPoint (UBase (ZMod p)))
  (σ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin 2) ℚ_[ℓ])

/-- **The character of `Sym¹⁰ σ`**: `χ₁₀(g) = h₁₀(Tr σ(g), det σ(g))`. -/
def sym10Char (g : EtaleFundamentalGroup (UBase (ZMod p)) x) : ℚ_[ℓ] :=
  symTraceR 10 (σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).trace (σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).det

/-- The degree of a closed point of `U_{𝔽_p}`. -/
abbrev degU (y : closedPoints (UBase (ZMod p))) : ℕ := residueDegree (UToSpec (ZMod p)) y.1

/-- **The `Sym¹⁰` point sum of `σ` over `𝔽_{p^N}`**: `Σ_{deg y ∣ N} deg y · χ₁₀(F_y^{N/deg y})`. -/
def sym10PointSum (N : ℕ) : ℚ_[ℓ] :=
  ∑ᶠ (y : closedPoints (UBase (ZMod p))) (_ : degU p y ∣ N), (degU p y : ℚ_[ℓ]) *
    sym10Char p ℓ x σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y ^ (N / degU p y))

/-- **`χ₁₀(F_y^m) = h₁₀(s_m(a_{E_y}, q_y), q_y^m)`**, from `Tr σ(F_y) = a_{E_y}` and `det σ(F_y) = q_y = #κ(y)`. -/
theorem sym10Char_frobenius_pow (htr : MonodromyFrobeniusTrace p ℓ x σ)
    (hdet : ∀ y : closedPoints (UBase (ZMod p)),
      (σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).det =
        ((Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) : ℚ_[ℓ]))
    (y : closedPoints (UBase (ZMod p))) (m : ℕ) :
    sym10Char p ℓ x σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y ^ m) =
      (symTrace 10 (powSum (curveAtPoint (ZMod p) y.1).traceOfFrobenius
        (Nat.card ((UBase (ZMod p)).residueField y.1)) m)
        ((Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) ^ m) : ℚ_[ℓ]) := by
  rw [sym10Char, map_pow, Units.val_pow_eq_pow_val,
    trace_pow_fin_two _ _ _ (htr y) (hdet y) m, Matrix.det_pow, hdet y, ← Int.cast_pow, symTraceR_intCast]

/-- **The join to `TauTrace`'s point side**: for any `ρ : π₁(U, x̄) →* GL_r(ℚ_ℓ)` whose character is `χ₁₀` of `σ`
(`Sym¹⁰ σ`), `pointSum ℓ (UToSpec (ZMod p)) x ρ N` is the `Sym¹⁰` point sum of `σ`. -/
theorem pointSum_eq_sym10PointSum {r : ℕ} (ρ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin r) ℚ_[ℓ])
    (hρ : ∀ g, (ρ g : Matrix (Fin r) (Fin r) ℚ_[ℓ]).trace = sym10Char p ℓ x σ g) (N : ℕ) :
    RH.TauWeilII.pointSum ℓ (UToSpec (ZMod p)) x ρ N = sym10PointSum p ℓ x σ N := by
  unfold RH.TauWeilII.pointSum sym10PointSum
  refine finsum_congr fun y => finsum_congr fun _ => ?_
  rw [← Units.val_pow_eq_pow_val, ← map_pow, hρ]

/-- **The point count on `U`, regrouped by closed points** (named; no cohomology): `towerSum p N` is
`Σ_{deg y ∣ N} deg y · h₁₀(s_{N/deg y}(a_{E_y}, q_y), q_y^{N/deg y})`. Its two ingredients are the port's regrouping
`finsum_fieldValuedPoints_eq_sum` of `U(𝔽_{p^N})` by closed points and `a_{E_y ⊗ 𝔽_{p^N}} = s_{N/deg y}(a_{E_y}, q_y)`
(`RH.WeilHodge.curveRoots_count`). -/
def TowerPointOrbits (N : ℕ) : Prop :=
  ((towerSum p N : ℤ) : ℚ_[ℓ]) =
    ∑ᶠ (y : closedPoints (UBase (ZMod p))) (_ : degU p y ∣ N), (degU p y : ℚ_[ℓ]) *
      (symTrace 10 (powSum (curveAtPoint (ZMod p) y.1).traceOfFrobenius
        (Nat.card ((UBase (ZMod p)).residueField y.1)) (N / degU p y))
        ((Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) ^ (N / degU p y)) : ℚ_[ℓ])

/-- **`towerSum p N` is the `Sym¹⁰` point sum of `σ`**, given its Frobenius traces and determinants and the point count
`TowerPointOrbits`. -/
theorem towerSum_eq_sym10PointSum (htr : MonodromyFrobeniusTrace p ℓ x σ)
    (hdet : ∀ y : closedPoints (UBase (ZMod p)),
      (σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).det =
        ((Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) : ℚ_[ℓ]))
    (N : ℕ) (hN : TowerPointOrbits p ℓ N) :
    ((towerSum p N : ℤ) : ℚ_[ℓ]) = sym10PointSum p ℓ x σ N := by
  rw [hN, sym10PointSum]
  refine finsum_congr fun y => finsum_congr fun _ => ?_
  rw [sym10Char_frobenius_pow p ℓ x σ htr hdet y]

/-- **The point side of the trace formula on `U` for `Sym¹⁰ σ`**: for `ρ` with character `χ₁₀` of `σ`,
`towerSum p N = pointSum ℓ (UToSpec (ZMod p)) x ρ N`, the left side of `pointSum_eq_alternating`. -/
theorem towerSum_eq_pointSum_sym10 (htr : MonodromyFrobeniusTrace p ℓ x σ)
    (hdet : ∀ y : closedPoints (UBase (ZMod p)),
      (σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).det =
        ((Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) : ℚ_[ℓ]))
    {r : ℕ} (ρ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin r) ℚ_[ℓ])
    (hρ : ∀ g, (ρ g : Matrix (Fin r) (Fin r) ℚ_[ℓ]).trace = sym10Char p ℓ x σ g)
    (N : ℕ) (hN : TowerPointOrbits p ℓ N) :
    ((towerSum p N : ℤ) : ℚ_[ℓ]) = RH.TauWeilII.pointSum ℓ (UToSpec (ZMod p)) x ρ N := by
  rw [pointSum_eq_sym10PointSum p ℓ x σ ρ hρ N, towerSum_eq_sym10PointSum p ℓ x σ htr hdet N hN]

end Sym10

end RH.WeilFamily
