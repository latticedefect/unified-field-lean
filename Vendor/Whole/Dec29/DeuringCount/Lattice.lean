import Vendor.Whole.Dec29.DeuringCount.Descent

/-!
# Deuring's count from the lattices of the lifts at the one place

Tom, 2026-12-29: "Deuring injection — Put FLT's Deuring lifts at one fixed place, closing Deuring's count".

Proved: every `𝔽_p`-curve of trace `t` has a Deuring lift of `(E_k, π + n)` at the one place (`exists_liftAt`), and two
classes whose lifts are `Ω`-isomorphic compatibly with `β'` are equal (`cls_eq_of_liftIso`). The complex-analytic
classification of the lifts is the statement below.

**`DeuringLattice p`**: for every `t² < 4p` there are lifts `L ω` of the classes of trace `t` at the one place and
`ι ω ∈ ℤ³`, a reduced form of discriminant `t² − 4p` with `formAut (ι ω) ≤ #Aut_{𝔽_p}(ω)`, such that equal forms give
lifts `Ω`-isomorphic compatibly with `β'`.

Classically, through `Ω ≅ ℂ`: `E'_ω = ℂ/Λ_ω`, `β'` is `z ↦ a_ω z`, `a_ω² − s a_ω + m = 0`; `ι ω` is the oriented reduced
form of `(Λ_ω, a_ω)`; equal oriented forms give homothetic lattices with the same `a`; `τ = i, ρ` give automorphisms of the
lift of order `4, 6` commuting with `β'`, which reduce and descend to `𝔽_p`. The lifts are taken with `Im(a_ω − n) > 0`.

* **`deuringInjection_of_deuringLattice`**: `DeuringLattice p → DeuringInjection p` (`cls_eq_of_liftIso`);
* **`deuringCount_of_deuringLattice`**, **`towerOne_of_deuringLattice`**.
-/

set_option autoImplicit false

noncomputable section

open WeierstrassCurve RH.LefschetzTau RH.WeilES

open scoped Classical

namespace RH.DeuringCount

/-- **The lattice classification of the lifts at the one place.** -/
def DeuringLattice (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ t ∈ hasseRange p,
    ∃ (L : ∀ ω : Cls p, traceCls p ω = t →
        LiftAt p ((curve p ω.out).baseChange (kbar p)) (frobShift p ω.out (nOf p t)))
      (ι : Cls p → ℤ × ℤ × ℤ),
      (∀ ω, traceCls p ω = t → IsReducedForm (4 * p - t ^ 2) (ι ω) ∧ formAut (ι ω) ≤ Nat.card (Aut p ω.out)) ∧
      ∀ ω₁ (h₁ : traceCls p ω₁ = t) ω₂ (h₂ : traceCls p ω₂ = t), ι ω₁ = ι ω₂ →
        ∃ (γ : VariableChange (Omega p))
          (hγ : γ • (L ω₁ h₁).E'.map (place p).V.subtype = (L ω₂ h₂).E'.map (place p).V.subtype),
          ∀ Q, Affine.Point.equivOfVariableChangeEq hγ ((L ω₂ h₂).β Q) =
            (L ω₁ h₁).β (Affine.Point.equivOfVariableChangeEq hγ Q)

variable (p : ℕ) [hp : Fact p.Prime]

/-- **The lattice classification gives the injection.** -/
theorem deuringInjection_of_deuringLattice (h5 : 5 ≤ p) (hL : DeuringLattice p) : DeuringInjection p := by
  intro t ht
  obtain ⟨L, ι, hred, hiso⟩ := hL t ht
  refine ⟨ι, ?_, hred⟩
  intro ω₁ h₁ ω₂ h₂ he
  obtain ⟨γ, hγ, hc⟩ := hiso ω₁ h₁ ω₂ h₂ he
  exact cls_eq_of_liftIso p h5 ω₁ ω₂ (L ω₁ h₁) (L ω₂ h₂) γ hγ hc

/-- **Deuring's count from the lattice classification**, at every prime `p ≥ 5`. -/
theorem deuringCount_of_deuringLattice (h5 : 5 ≤ p) (hL : DeuringLattice p) : DeuringCount p :=
  deuringCount_of_deuringInjection p h5 (deuringInjection_of_deuringLattice p h5 hL)

/-- **The first floor from the lattice classification and Eichler–Selberg.** -/
theorem towerOne_of_deuringLattice (h5 : 5 ≤ p) (hL : DeuringLattice p) (hE : EichlerSelberg12 p) : TowerOne p :=
  towerOne_of_deuringInjection p h5 (deuringInjection_of_deuringLattice p h5 hL) hE

end RH.DeuringCount
