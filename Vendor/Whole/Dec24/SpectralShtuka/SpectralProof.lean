import Vendor.Whole.Dec24.SpectralShtuka.SpectralRungs
import Vendor.Whole.Dec14.ProofStitch.ProofStitch
import Vendor.Whole.Dec24.FourRows.FourRows

/-!
# SpectralProof: Beal's spectral conditions on the proof's shtuka picture

The proof path ends in `RH.ProofStitch.shtuka_picture_proved` (and `shtuka_picture_5040_proved`): the whole picture of the
rank-8 and rank-16 shtuka, with ERH and the GRH root discharged by OpenAI's and Alpöge's proofs, from five open nodes,
`WardBalanced16`, `CountCL`, `DeligneDelta ℓ` (or the 5040 mend), `DeligneBound` and `LehmerTau`
(Tom: "well wire it the fuck up to the proof there has to be more").

* **Beal's two conditions replace Deligne and Lehmer.** `DeligneBound` is Δ's local Riemann hypothesis at every prime,
  Beal's conjugation branch (`deligneBound_iff_local_rh`), and `LehmerTau` is Beal's admissibility of Δ's Satake ratios
  (`lehmerTau_iff_admissible`); so the picture follows from the genus nodes, `DeligneDelta ℓ` and Beal's two conditions
  (`shtuka_picture_of_beal`, `shtuka_picture_5040_of_beal`).
* **The picture below 50, with no hypothesis.** Its Δ side holds at every prime below 50 (the gap at least the touch,
  the matter's real angle with algebraic phase, the roots on the spin circle at `Re s = ½`, the phases independent with
  `π`), with its proved sides (ERH, the zeros' touch, the photon's zero lines, the strips, the twists mod 5040):
  `shtuka_picture_below_fifty`.
* **Δ's phases algebraically, under Schanuel alone.** With `RH.FourRows.logIndependence_of_schanuel`, `π` and Δ's angles at
  any distinct primes below 50 are algebraically independent over `ℚ` under OpenAI's Schanuel
  (`delta_phases_algebraic_of_schanuel_lt_fifty`), the door `RH.PhaseIndependence.delta_phases_algebraic` with its three
  hypotheses reduced to one.
-/

set_option autoImplicit false

namespace RH.SpectralShtuka

open RH.Rank16Holonomy RH.GluedGenus RH.ShtukaFamily RH.PhaseIndependence RH.PhaseIndependence.Shtuka
open RH.ShtukaRungs (satake)
open RH.OpenAIERH.Tensor (rungSpin)

/-! ## 33. Beal's two conditions replace Deligne and Lehmer -/

/-- **The shtuka picture from the genus, `DeligneDelta ℓ` and Beal's two conditions on Δ.** -/
theorem shtuka_picture_of_beal (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd) (hC : CountCL nbrOdd)
    (ℓ : ℕ) [Fact ℓ.Prime] (hD : DeligneDelta ℓ)
    (hRH : ∀ p : ℕ, p.Prime →
      ∀ s : ℂ, RH.PhotonRenorm.heckePoly ((tau p : ℝ) / (p : ℝ) ^ 5) p s = 0 → s.re = 1 / 2)
    (hB : ∀ p : ℕ, p.Prime → ∀ α β : OAI.NumberTheory.Beal.Cyclic.Qbar,
      α + β = ((tau p : ℤ) : OAI.NumberTheory.Beal.Cyclic.Qbar) →
        α * β = (((p : ℤ) ^ 11 : ℤ) : OAI.NumberTheory.Beal.Cyclic.Qbar) →
          ∀ t ∈ ({α / β, β / α} : Finset OAI.NumberTheory.Beal.Cyclic.Qbar), t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) :
    ShtukaPicture nbrOdd :=
  RH.ProofStitch.shtuka_picture_proved nbrOdd hW hC ℓ hD (deligneBound_iff_local_rh.2 hRH)
    (lehmerTau_iff_admissible.2 hB)

/-- **The same through the 5040 mend.** -/
theorem shtuka_picture_5040_of_beal (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd)
    (hC : CountCL nbrOdd) (ℓ : ℕ) [Fact ℓ.Prime] (hdesc : QuadraticDescent (8 * 2) ℓ)
    (htr : ∀ D, Squarefree D → 0 < D →
      ∃ U : UnitaryGenus D, UnitaryTransfer (rank16 nbrOdd) U ∧ UnitaryHolonomy5040 ℓ U)
    (htw : Twist5040 ℓ (rank16 nbrOdd))
    (hRH : ∀ p : ℕ, p.Prime →
      ∀ s : ℂ, RH.PhotonRenorm.heckePoly ((tau p : ℝ) / (p : ℝ) ^ 5) p s = 0 → s.re = 1 / 2)
    (hB : ∀ p : ℕ, p.Prime → ∀ α β : OAI.NumberTheory.Beal.Cyclic.Qbar,
      α + β = ((tau p : ℤ) : OAI.NumberTheory.Beal.Cyclic.Qbar) →
        α * β = (((p : ℤ) ^ 11 : ℤ) : OAI.NumberTheory.Beal.Cyclic.Qbar) →
          ∀ t ∈ ({α / β, β / α} : Finset OAI.NumberTheory.Beal.Cyclic.Qbar), t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) :
    ShtukaPicture nbrOdd :=
  RH.ProofStitch.shtuka_picture_5040_proved nbrOdd hW hC ℓ hdesc htr htw (deligneBound_iff_local_rh.2 hRH)
    (lehmerTau_iff_admissible.2 hB)

/-! ## 34. The picture below 50, with no hypothesis -/

/-- Δ's matter at a prime below 50: a real angle with algebraic phase. -/
theorem matterTouch_lt_fifty {p : ℕ} (h : p ∈ primesBelowFifty) :
    (tau p : ℝ) = 2 * Real.sqrt ((p ^ 11 : ℕ) : ℝ) * Real.cos (deltaAngle p) ∧
      Complex.exp ((deltaAngle p : ℂ) * Complex.I) ∈ algebraicClosure ℚ ℂ :=
  heckeAngle_spec (pow_pos (prime_of_mem_primesBelowFifty h).pos 11) (tau_sq_le_of_deligne (deligne_at_lt_fifty h))

/-- **The shtuka picture below 50, with no hypothesis**: at every prime below 50 the rank-16 gap is at least the touch,
Δ's matter touches at a real angle with algebraic phase, Δ's roots are on the spin circle at `Re s = ½`, and Δ's angles
at distinct primes below 50 are independent with `π`; with ERH, the zeros' touch, the photon's zero lines, the Hecke and
Artin strips and the twists mod 5040, from OpenAI's and Alpöge's proofs. -/
theorem shtuka_picture_below_fifty :
    (∀ p ∈ primesBelowFifty,
      (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 ≤ (gap16 p : ℝ) ∧
        0 < (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2) ∧
    (∀ p ∈ primesBelowFifty,
      (tau p : ℝ) = 2 * Real.sqrt ((p ^ 11 : ℕ) : ℝ) * Real.cos (deltaAngle p) ∧
        Complex.exp ((deltaAngle p : ℂ) * Complex.I) ∈ algebraicClosure ℚ ℂ) ∧
    (∀ p ∈ primesBelowFifty, ∃ s : ℂ, s.re = 1 / 2 ∧ satake (p ^ 11) (deltaAngle p) = ((p ^ 11 : ℕ) : ℂ) ^ s) ∧
    (∀ (ι : Type) [Fintype ι] (p : ι → ℕ), (∀ j, p j ∈ primesBelowFifty) → Function.Injective p →
      LinearIndependent ℚ (fun o : Option ι => Option.elim o Real.pi (fun j => deltaAngle (p j)))) ∧
    RH.OpenAIERH.CriticalLine ∧ ZerosTouch ∧
    (∀ (j : ℕ) (s : ℂ), riemannZeta (s - j) = 0 → (j : ℝ) < s.re → s.re < j + 1 → s.re = j + 1 / 2) ∧
    type_of% (strips_of_criticalLine RH.ProofStitch.criticalLine_openai) ∧
    (∀ (χ : DirichletCharacter ℂ 5040) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) →
      DirichletCharacter.LFunction χ s ≠ 0) :=
  ⟨fun _ h => gap16_touch_lt_fifty h, fun _ h => matterTouch_lt_fifty h,
    fun _ h => (delta_on_spin_circle_lt_fifty h).2.2.2,
    fun _ _ p hp hinj => delta_phases_lt_fifty p hp hinj,
    RH.ProofStitch.criticalLine_openai, RH.ProofStitch.zerosTouch,
    fun j s hz h0 h1 => photon_zero_lines RH.ProofStitch.riemannHypothesis_alpoge j s hz h0 h1,
    strips_of_criticalLine RH.ProofStitch.criticalLine_openai, twists_of_grhRoot RH.ProofStitch.grhRoot⟩

/-! ## 35. Δ's phases algebraically, under Schanuel alone -/

/-- **Under OpenAI's Schanuel, `π` and Δ's angles at distinct primes below 50 are algebraically independent.** -/
theorem delta_phases_algebraic_of_schanuel_lt_fifty (hS : OAISchanuel) {ι : Type} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ j, p j ∈ primesBelowFifty) (hinj : Function.Injective p) :
    AlgebraicIndependent ℚ (fun o : Option ι => Option.elim o Real.pi (fun j => deltaAngle (p j))) := by
  have h := holonomy_heckeAngles_of_logIndependence (RH.FourRows.logIndependence_of_schanuel hS) p
    (fun j => prime_of_mem_primesBelowFifty (hp j)) hinj (fun _ => 11) (fun j => tau (p j))
    (fun j => tau_sq_le_of_deligne (deligne_at_lt_fifty (hp j)))
    (fun j => not_dvd_tau_sq (prime_of_mem_primesBelowFifty (hp j)) (deligne_at_lt_fifty (hp j))
      (tau_ne_zero_lt_fifty (hp j)))
  exact h

end RH.SpectralShtuka
