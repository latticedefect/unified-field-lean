import Vendor.Whole.Dec29.Sym10Weil.Deligne
import Vendor.Whole.Dec29.Sym10Weil.Weight0
import Vendor.Whole.Dec29.WeilFamily.DegreeZero
import Vendor.Whole.Dec14.FreyStitch.SpinCircle

/-!
# Weil II's hypothesis on `U` for `ρ = Sym¹⁰ σ ⊗ det σ⁻⁵`

Tom, 2026-12-29: "Go after Sym¹⁰".

On `U = Spec 𝔽_p[A, B][1/(4A³ + 27B²)]`, `p ≥ 5`, the monodromy `σ : π₁(U, x̄) → GL₂(ℚ_ℓ)` of the universal curve has
`Tr σ(F_y) = a_{E_y}` and `det σ(F_y) = #κ(y)` at every closed point `y` (`RH.WeilFamily.exists_monodromy_rep_frobenius`,
every `ℓ ≠ p`). Its weight-0 twist `ρ = sym10Weight0 ∘ σ` (`RH.SymPower`) satisfies the hypothesis of Weil II
(`Stacks.EtaleCohomology.LAdicSheaf.weightBound`):

* `cardAt_ne_zero`, **`hasse_U`**: `a_{E_y}² ≤ 4 #κ(y)` at every closed point (`RH.FreyStitch.hasse_bound`; `E_y` is elliptic
  since `4A³ + 27B²` is a unit on `U` and `2 ≠ 0`, `κ(y)` is finite);
* **`charpoly_sym10_frobenius`**: `charpoly ρ(F_y) = sym10TwistPoly a_{E_y} #κ(y)` (`charpoly_sym10Weight0_eq`);
* `hasDeligneConclusions_U`: `HasDeligneConclusions` for any `ρ` with those Frobenius characteristic polynomials and
  continuous companions at the primes `ℓ' ≠ p` (`hasDeligneConclusions_of_sym10TwistPoly`);
* **`hasDeligneConclusions_sym10`**: for every `σ` with the Frobenius traces and determinants of the monodromy,
  `∀ ι, HasDeligneConclusions (geometricFrobeniusFamily (UToSpec (ZMod p)) x) p ι (sym10Weight0 ℚ_[ℓ] ∘ σ)`, the companions
  being `sym10Weight0 ℚ_[ℓ'] ∘ σ'` for the monodromy `σ'` at `ℓ'` (`exists_monodromy_rep_frobenius` at `ℓ'`);
* `exists_sym10_hasDeligneConclusions`: the monodromy `σ` at `ℓ ≠ p` together with continuity of `ρ` and all of the above.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Stacks.Frobenius Polynomial RH.WeilFamily

namespace RH.Sym10Weil

variable (p : ℕ) [Fact p.Prime]

/-- `a_{E_y}`, the trace of Frobenius of the fibre of the universal curve at a closed point `y` of `U_{𝔽_p}`. -/
abbrev traceAt (y : closedPoints (UBase (ZMod p))) : ℤ := (curveAtPoint (ZMod p) y.1).traceOfFrobenius

/-- `q_y = #κ(y)`. -/
abbrev cardAt (y : closedPoints (UBase (ZMod p))) : ℕ := Nat.card ((UBase (ZMod p)).residueField y.1)

theorem cardAt_ne_zero (y : closedPoints (UBase (ZMod p))) : cardAt p y ≠ 0 := by
  have := finite_residueField_U p y
  exact Nat.card_pos.ne'

/-- **Hasse at every closed point of `U`**: `a_{E_y}² ≤ 4 #κ(y)`, for `p ≥ 5`. -/
theorem hasse_U (hp : 5 ≤ p) (y : closedPoints (UBase (ZMod p))) : traceAt p y ^ 2 ≤ 4 * (cardAt p y : ℤ) := by
  have := finite_residueField_U p y
  have := univCurve_isElliptic (ZMod p) (two_ne_zero_zmod hp)
  have : (curveAtPoint (ZMod p) y.1).IsElliptic :=
    show ((univCurve (ZMod p)).map (evalAt (ZMod p) y.1)).IsElliptic from inferInstance
  exact RH.FreyStitch.hasse_bound _

/-- **`HasDeligneConclusions` on `U`** for any `ρ : π₁(U, x̄) →* GL₁₁(ℚ_ℓ)` whose Frobenius characteristic polynomials are
`sym10TwistPoly a_{E_y} #κ(y)`, given continuous companions with the same characteristic polynomials at every `ℓ' ≠ p`. -/
theorem hasDeligneConclusions_U (hp : 5 ≤ p) (ℓ : ℕ) [Fact ℓ.Prime] (x : GeometricPoint (UBase (ZMod p)))
    (ρ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin 11) ℚ_[ℓ])
    (hρ : ∀ y, ((ρ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : GL (Fin 11) ℚ_[ℓ]) :
      Matrix (Fin 11) (Fin 11) ℚ_[ℓ]).charpoly = (sym10TwistPoly (traceAt p y) (cardAt p y)).map (algebraMap ℚ ℚ_[ℓ]))
    (hcomp : ∀ (ℓ' : ℕ) [Fact ℓ'.Prime], ℓ' ≠ p →
      ∃ ρ' : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin 11) ℚ_[ℓ'], Continuous ρ' ∧
        ∀ y, ((ρ' (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : GL (Fin 11) ℚ_[ℓ']) :
          Matrix (Fin 11) (Fin 11) ℚ_[ℓ']).charpoly =
            (sym10TwistPoly (traceAt p y) (cardAt p y)).map (algebraMap ℚ ℚ_[ℓ']))
    (ι : ℚ_[ℓ] →+* ℂ) :
    HasDeligneConclusions (geometricFrobeniusFamily (UToSpec (ZMod p)) x) p ι ρ :=
  hasDeligneConclusions_of_sym10TwistPoly _ p ι (traceAt p) (cardAt p) (cardAt_ne_zero p) (hasse_U p hp) ρ hρ hcomp

/-- **The Frobenius characteristic polynomials of `sym10Weight0 ∘ σ`**: for `σ` with `Tr σ(F_y) = a_{E_y}` and
`det σ(F_y) = #κ(y)`, `charpoly (sym10Weight0 σ(F_y)) = sym10TwistPoly a_{E_y} #κ(y)`. -/
theorem charpoly_sym10_frobenius (ℓ : ℕ) [Fact ℓ.Prime] (x : GeometricPoint (UBase (ZMod p)))
    (σ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin 2) ℚ_[ℓ]) (htr : MonodromyFrobeniusTrace p ℓ x σ)
    (hdet : ∀ y : closedPoints (UBase (ZMod p)),
      (σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).det =
        ((Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) : ℚ_[ℓ]))
    (y : closedPoints (UBase (ZMod p))) :
    ((((RH.SymPower.sym10Weight0 ℚ_[ℓ]).comp σ) (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) :
      GL (Fin (10 + 1)) ℚ_[ℓ]) : Matrix (Fin (10 + 1)) (Fin (10 + 1)) ℚ_[ℓ]).charpoly =
        (sym10TwistPoly (traceAt p y) (cardAt p y)).map (algebraMap ℚ ℚ_[ℓ]) :=
  charpoly_sym10Weight0_eq _ _ _ (htr y) (by rw [hdet y, Int.cast_natCast]) (cardAt_ne_zero p y)

/-- **Weil II's hypothesis for `ρ = Sym¹⁰ σ ⊗ det σ⁻⁵` on `U`.** For `p ≥ 5`, a prime `ℓ`, and any
`σ : π₁(U, x̄) →* GL₂(ℚ_ℓ)` with the Frobenius traces `a_{E_y}` and determinants `#κ(y)` of the monodromy of the universal
curve, `sym10Weight0 ℚ_[ℓ] ∘ σ` has the conclusions of Deligne's conjecture along every `ι : ℚ_ℓ → ℂ`: rational Frobenius
characteristic polynomials, unit eigenvalues (Hasse), and companions `sym10Weight0 ℚ_[ℓ'] ∘ σ'` at every `ℓ' ≠ p`. -/
theorem hasDeligneConclusions_sym10 (hp : 5 ≤ p) (ℓ : ℕ) [Fact ℓ.Prime] (x : GeometricPoint (UBase (ZMod p)))
    (σ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin 2) ℚ_[ℓ]) (htr : MonodromyFrobeniusTrace p ℓ x σ)
    (hdet : ∀ y : closedPoints (UBase (ZMod p)),
      (σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).det =
        ((Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) : ℚ_[ℓ])) :
    ∀ ι : ℚ_[ℓ] →+* ℂ, HasDeligneConclusions (geometricFrobeniusFamily (UToSpec (ZMod p)) x) p ι
      ((RH.SymPower.sym10Weight0 ℚ_[ℓ]).comp σ) := by
  intro ι
  refine hasDeligneConclusions_U p hp ℓ x _ (charpoly_sym10_frobenius p ℓ x σ htr hdet) (fun ℓ' _ hℓ' => ?_) ι
  obtain ⟨σ', hσ'c, htr', hdet'⟩ := exists_monodromy_rep_frobenius p ℓ' hp hℓ' x
  exact ⟨(RH.SymPower.sym10Weight0 ℚ_[ℓ']).comp σ', (RH.SymPower.continuous_sym10Weight0 ℓ').comp hσ'c,
    charpoly_sym10_frobenius p ℓ' x σ' htr' hdet'⟩

/-- **The monodromy and its twisted `Sym¹⁰`, with Weil II's hypothesis**: for `p ≥ 5` and `ℓ ≠ p` there is a continuous
`σ : π₁(U, x̄) →* GL₂(ℚ_ℓ)` with `Tr σ(F_y) = a_{E_y}`, `det σ(F_y) = #κ(y)`, such that `ρ = sym10Weight0 ℚ_[ℓ] ∘ σ` is
continuous, has `charpoly ρ(F_y) = sym10TwistPoly a_{E_y} #κ(y)`, and satisfies `HasDeligneConclusions` along every `ι`. -/
theorem exists_sym10_hasDeligneConclusions (hp : 5 ≤ p) (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p)
    (x : GeometricPoint (UBase (ZMod p))) :
    ∃ σ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin 2) ℚ_[ℓ], Continuous σ ∧
      MonodromyFrobeniusTrace p ℓ x σ ∧
      (∀ y : closedPoints (UBase (ZMod p)),
        (σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).det =
          ((Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) : ℚ_[ℓ])) ∧
      Continuous ((RH.SymPower.sym10Weight0 ℚ_[ℓ]).comp σ) ∧
      (∀ y, ((((RH.SymPower.sym10Weight0 ℚ_[ℓ]).comp σ) (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) :
        GL (Fin (10 + 1)) ℚ_[ℓ]) : Matrix (Fin (10 + 1)) (Fin (10 + 1)) ℚ_[ℓ]).charpoly =
          (sym10TwistPoly (traceAt p y) (cardAt p y)).map (algebraMap ℚ ℚ_[ℓ])) ∧
      ∀ ι : ℚ_[ℓ] →+* ℂ, HasDeligneConclusions (geometricFrobeniusFamily (UToSpec (ZMod p)) x) p ι
        ((RH.SymPower.sym10Weight0 ℚ_[ℓ]).comp σ) := by
  obtain ⟨σ, hσc, htr, hdet⟩ := exists_monodromy_rep_frobenius p ℓ hp hℓp x
  exact ⟨σ, hσc, htr, hdet, (RH.SymPower.continuous_sym10Weight0 ℓ).comp hσc,
    charpoly_sym10_frobenius p ℓ x σ htr hdet, hasDeligneConclusions_sym10 p hp ℓ x σ htr hdet⟩

end RH.Sym10Weil
