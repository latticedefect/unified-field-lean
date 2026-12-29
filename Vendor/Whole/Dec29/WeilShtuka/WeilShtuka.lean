import Vendor.Whole.Dec29.WeilShtuka.SheafTower
import Vendor.Whole.Dec14.ProofStitch.ProofStitch
import Vendor.Whole.Dec24.SpectralShtuka.SpectralWitt
import Vendor.Whole.Dec25.PictureJoins.LehmerTurn

/-!
# The shtuka with `DeligneBound` replaced by the Weil-side inputs

Tom, 2026-12-29: "go do all of it". The shtuka picture of `RH.PhaseIndependence.Shtuka` (`ShtukaWire.lean`), its form with
both proofs of RH in (`RH.ProofStitch.shtuka_picture_proved`), its form on the lattices' own counts
(`RH.SpectralShtuka.shtuka_picture_genus`), the rank-16 mass gap (`RH.Rank16Holonomy.massGap_rank16`) and `Δ`'s phases
(`RH.PhaseIndependence.delta_phases_of_deligne_lehmer`) take `DeligneBound`. Here they take `SheafTower` (`SheafTower.lean`):
the `Sym¹⁰` sheaf input and the tower identity at every `p ≥ 5`, which AxiomMath's Weil conjectures (through Deligne's
occurrence) or Weil II with coefficients supply on the port side (`WeilShtukaPort.lean`). Every file here reaches
grh-compact (through `RH.generalized_riemann_hypothesis`), so none of it can import the port; the join is the shared
proposition `SheafTowerAt p`.

**Prime by prime.** Where the tree's lemma is local, the statement at `p` uses the inputs at `p` alone:
* `localRH_of_sheafTowerAt`: every zero of `1 − (τ(p)/p⁵) p^{−s} + p·p^{−2s}` is on `Re s = ½`
  (`RH.SpectralShtuka.deligne_at_iff_local_rh`);
* `gap16_of_sheafTowerAt`: the rank-16 gap at `p` is at least `(1 + p + p² + p³)(p^{11/2} − 1)² > 0`
  (`RH.ShtukaFamily.gap16_ge_touch`);
* `delta_touch_of_sheafTowerAt`: `τ(p) = 2√(p¹¹) cos θ_p` with `e^{iθ_p}` algebraic (`RH.PhaseIndependence.heckeAngle_spec`);
* `delta_on_spin_circle_of_sheafTowerAt`: `Δ`'s Hecke roots at `p` on the spin circle of rung `p¹¹ + 1`, `= (p¹¹)^s` with
  `Re s = ½` (`RH.ShtukaRungs.satake_facts`);
* `rapidity_of_sheafTowerAt`: with `τ(p) ≠ 0`, `|τ(p)| = 2p^{11/2}/cosh u` for a real `u`
  (`RH.PictureJoins.LehmerTurn.deligne_lehmer_at_iff_rapidity`).

**At every prime** (the consumers whose hypothesis is the global bound): `massGap_rank16_of_sheafTower`,
`delta_phases_of_sheafTower`, `delta_on_inner_horizon_of_sheafTower`, `shtuka_picture_of_sheafTower` (with OpenAI's ERH
input), `shtuka_picture_proved_of_sheafTower` and `shtuka_picture_5040_proved_of_sheafTower` (both proofs of RH in),
`shtuka_picture_genus_of_sheafTower` (on the lattices' counts, Witt proved).
-/

set_option autoImplicit false

noncomputable section

open RH.Rank16Holonomy RH.TowerCancellation RH.TauSheaf RH.GluedGenus RH.ShtukaFamily RH.PhaseIndependence
open RH.PhaseIndependence.Shtuka
open RH.ShtukaRungs (satake satake_facts)
open RH.OpenAIERH.Tensor (kerrRm rungMass rungSpin rung_horizons)
open OAI.NumberTheory.Beal.Cyclic (Qbar)

local notation "ℚ̄" => algebraicClosure ℚ ℂ

namespace RH.WeilShtuka

/-! ## Prime by prime -/

section Local

variable {p : ℕ} (hp : p.Prime)

include hp

/-- **`Δ`'s local Riemann hypothesis at `p` from the Weil-side inputs at `p`.** -/
theorem localRH_of_sheafTowerAt (h : SheafTowerAt p) :
    ∀ s : ℂ, RH.PhotonRenorm.heckePoly ((tau p : ℝ) / (p : ℝ) ^ 5) p s = 0 → s.re = 1 / 2 :=
  (RH.SpectralShtuka.deligne_at_iff_local_rh hp).1 (deligneAt_of_sheafTowerAt hp h)

/-- **The rank-16 gap at `p` from the Weil-side inputs at `p`**: at least `(1 + p + p² + p³)(√(p¹¹) − 1)²`, which is
positive. -/
theorem gap16_of_sheafTowerAt (h : SheafTowerAt p) :
    (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 ≤ (gap16 p : ℝ) ∧
      0 < (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 :=
  gap16_ge_touch p hp.two_le (by rw [sqrt_pow_eleven]; exact deligneAt_of_sheafTowerAt hp h)

/-- The rank-16 gap at `p` is positive, from the Weil-side inputs at `p`. -/
theorem gap16_pos_of_sheafTowerAt (h : SheafTowerAt p) : 0 < gap16 p := by
  obtain ⟨h1, h2⟩ := gap16_of_sheafTowerAt hp h
  exact_mod_cast h2.trans_le h1

/-- **`Δ`'s matter touches at `p`** from the Weil-side inputs at `p`: `τ(p) = 2√(p¹¹) cos θ_p` at the real angle
`θ_p = deltaAngle p`, with `e^{iθ_p}` algebraic. -/
theorem delta_touch_of_sheafTowerAt (h : SheafTowerAt p) :
    (tau p : ℝ) = 2 * Real.sqrt ((p ^ 11 : ℕ) : ℝ) * Real.cos (deltaAngle p) ∧
      Complex.exp ((deltaAngle p : ℂ) * Complex.I) ∈ ℚ̄ :=
  heckeAngle_spec (pow_pos hp.pos 11) (tau_sq_le_of_deligne (deligneAt_of_sheafTowerAt hp h))

/-- **`Δ`'s roots at `p` on the spin circle of rung `p¹¹ + 1`**, from the Weil-side inputs at `p`: the Hecke polynomial
`X² − τ(p)X + p¹¹` is `(X − α)(X − ᾱ)` with `α = p^{11/2} e^{iθ_p}`, `|α|` twice the spin of the rung, `ᾱ = p¹¹/α`, and
`α = (p¹¹)^s` with `Re s = ½`. -/
theorem delta_on_spin_circle_of_sheafTowerAt (h : SheafTowerAt p) :
    (∀ x : ℂ, x ^ 2 - (tau p : ℂ) * x + ((p ^ 11 : ℕ) : ℂ) =
      (x - satake (p ^ 11) (deltaAngle p)) * (x - (starRingEnd ℂ) (satake (p ^ 11) (deltaAngle p)))) ∧
    ‖satake (p ^ 11) (deltaAngle p)‖ = 2 * rungSpin (((p ^ 11 : ℕ) : ℝ) + 1) ∧
    (starRingEnd ℂ) (satake (p ^ 11) (deltaAngle p)) = ((p ^ 11 : ℕ) : ℂ) / satake (p ^ 11) (deltaAngle p) ∧
    ∃ s : ℂ, s.re = 1 / 2 ∧ satake (p ^ 11) (deltaAngle p) = ((p ^ 11 : ℕ) : ℂ) ^ s := by
  obtain ⟨h1, h2, h3, h4⟩ := satake_facts (p ^ 11) (Nat.one_lt_pow (by norm_num) hp.one_lt) (deltaAngle p)
  have ht : ((2 * Real.sqrt ((p ^ 11 : ℕ) : ℝ) * Real.cos (deltaAngle p) : ℝ) : ℂ) = (tau p : ℂ) := by
    rw [← (delta_touch_of_sheafTowerAt hp h).1]; norm_cast
  exact ⟨fun x => by rw [← ht]; exact h1 x, h2, h3, h4⟩

/-- **`Δ` at `p` as a finite rapidity**, from the Weil-side inputs at `p` and `τ(p) ≠ 0`:
`|τ(p)| = 2p^{11/2}/cosh u` for a real `u`. -/
theorem rapidity_of_sheafTowerAt (h : SheafTowerAt p) (hL : tau p ≠ 0) :
    ∃ u : ℝ, |(tau p : ℝ)| = 2 * (p : ℝ) ^ ((11 : ℝ) / 2) / Real.cosh u :=
  (RH.PictureJoins.LehmerTurn.deligne_lehmer_at_iff_rapidity hp.pos).1 ⟨deligneAt_of_sheafTowerAt hp h, hL⟩

end Local

/-! ## At every prime -/

/-- **`Δ`'s local Riemann hypothesis at every prime** from the Weil-side inputs (`deligneBound_iff_local_rh`). -/
theorem localRH_of_sheafTower (h : SheafTower) :
    ∀ p : ℕ, p.Prime → ∀ s : ℂ, RH.PhotonRenorm.heckePoly ((tau p : ℝ) / (p : ℝ) ^ 5) p s = 0 → s.re = 1 / 2 :=
  RH.SpectralShtuka.deligneBound_iff_local_rh.1 (deligneBound_of_sheafTower h)

/-- **The mass gap of the rank-16 gluing walk** (`massGap_rank16`) from the Weil-side inputs: the constants are the unique
vacuum, the spectrum is `{0, gap16 p}`, `691 ∣ gap16 p` and `gap16 p > 0`. -/
theorem massGap_rank16_of_sheafTower (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) (h : SheafTower)
    (p : ℕ) (hp : p.Prime) :
    (ham16 nbrOdd p).mulVec ![1, 1] = 0 ∧
    (∀ w, (ham16 nbrOdd p).mulVec w = 0 ↔ ∃ c : ℚ, w = c • ![1, 1]) ∧
    (∀ w, w ≠ 0 → ∀ E : ℚ, (ham16 nbrOdd p).mulVec w = E • w → E = 0 ∨ E = gap16 p) ∧
    gap16 p = (1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℚ) ^ 11 - tau p) ∧
    (∃ k : ℤ, gap16 p = 691 * k) ∧ 0 < gap16 p :=
  massGap_rank16 nbrOdd hCL (deligneBound_of_sheafTower h) p hp

/-- **`Δ`'s phases are independent with `π`** (`delta_phases_of_deligne_lehmer`) from the Weil-side inputs and Lehmer. -/
theorem delta_phases_of_sheafTower (h : SheafTower) (hL : LehmerTau) {ι : Type*} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) :
    LinearIndependent ℚ (fun o : Option ι => Option.elim o Real.pi (fun j => deltaAngle (p j))) :=
  delta_phases_of_deligne_lehmer (deligneBound_of_sheafTower h) hL p hp hinj

/-- **`Δ` on the inner horizon of every rung** (`delta_on_inner_horizon`) from the Weil-side inputs. -/
theorem delta_on_inner_horizon_of_sheafTower (h : SheafTower) {D : ℝ} (hD : 2 ≤ D) {p : ℕ} (hp : p.Prime) :
    ∃ s : ℂ, s.re = kerrRm (rungMass D) (rungSpin D) ∧
      satake (p ^ 11) (deltaAngle p) = ((p ^ 11 : ℕ) : ℂ) ^ s :=
  delta_on_inner_horizon (deligneBound_of_sheafTower h) hD hp

/-- **The shtuka picture** (`shtuka_picture`) with `DeligneBound` replaced by the Weil-side inputs: the open nodes
`WardBalanced16`, `CountCL`, `DeligneDelta ℓ`, `SheafTower`, `LehmerTau`, `GainLowerBound` and the GRH root. -/
theorem shtuka_picture_of_sheafTower (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd)
    (hC : CountCL nbrOdd) (ℓ : ℕ) [Fact ℓ.Prime] (hD : DeligneDelta ℓ) (h : SheafTower) (hL : LehmerTau)
    (hG : OAI.NumberTheory.ExtendedRiemannHypothesis.GainLowerBound) (hGRH : GRHRoot) : ShtukaPicture nbrOdd :=
  shtuka_picture nbrOdd hW hC ℓ hD (deligneBound_of_sheafTower h) hL hG hGRH

/-- **The shtuka picture with both proofs of RH in** (`RH.ProofStitch.shtuka_picture_proved`), `DeligneBound` replaced
by the Weil-side inputs: what is left is the genus at odd primes, `DeligneDelta ℓ`, `SheafTower` and `LehmerTau`. -/
theorem shtuka_picture_proved_of_sheafTower (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd)
    (hC : CountCL nbrOdd) (ℓ : ℕ) [Fact ℓ.Prime] (hD : DeligneDelta ℓ) (h : SheafTower) (hL : LehmerTau) :
    ShtukaPicture nbrOdd :=
  RH.ProofStitch.shtuka_picture_proved nbrOdd hW hC ℓ hD (deligneBound_of_sheafTower h) hL

/-- **The same through the 5040 mend** (`RH.ProofStitch.shtuka_picture_5040_proved`). -/
theorem shtuka_picture_5040_proved_of_sheafTower (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd)
    (hC : CountCL nbrOdd) (ℓ : ℕ) [Fact ℓ.Prime] (hdesc : QuadraticDescent (8 * 2) ℓ)
    (htr : ∀ D, Squarefree D → 0 < D →
      ∃ U : UnitaryGenus D, UnitaryTransfer (rank16 nbrOdd) U ∧ UnitaryHolonomy5040 ℓ U)
    (htw : Twist5040 ℓ (rank16 nbrOdd)) (h : SheafTower) (hL : LehmerTau) : ShtukaPicture nbrOdd :=
  RH.ProofStitch.shtuka_picture_5040_proved nbrOdd hW hC ℓ hdesc htr htw (deligneBound_of_sheafTower h) hL

/-- **The shtuka picture on the lattices' own counts** (`RH.SpectralShtuka.shtuka_picture_genus`, Witt proved), with `Δ`'s
local Riemann hypothesis supplied by the Weil-side inputs: what is left is `CountCL`, `DeligneDelta ℓ`, `SheafTower` and
Beal's admissibility on the class `p ≡ −1 (mod 691)`. -/
theorem shtuka_picture_genus_of_sheafTower (hC : CountCL RH.D16Rung.genusNbr) (ℓ : ℕ) [Fact ℓ.Prime]
    (hD : DeligneDelta ℓ) (h : SheafTower)
    (hB : ∀ p : ℕ, p.Prime → (p : ZMod 691) = -1 → ∀ α β : Qbar, α + β = ((tau p : ℤ) : Qbar) →
      α * β = (((p : ℤ) ^ 11 : ℤ) : Qbar) → ∀ t ∈ ({α / β, β / α} : Finset Qbar), t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) :
    ShtukaPicture RH.D16Rung.genusNbr :=
  RH.SpectralShtuka.shtuka_picture_genus hC ℓ hD (localRH_of_sheafTower h) hB

end RH.WeilShtuka
