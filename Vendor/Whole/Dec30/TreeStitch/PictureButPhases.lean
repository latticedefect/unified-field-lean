import Vendor.Whole.Dec30.TreeStitch.ChenevierLannes

/-!
# The shtuka picture of the rank-16 lattices, all but the phases, with no Lehmer hypothesis

Tom, 2026-12-31: "Package the 15 fields. State the picture minus the phases as one theorem, with no Lehmer hypothesis".

`RH.PhaseIndependence.Shtuka.ShtukaPicture` has sixteen fields. In its proof (`shtuka_picture_of`) Lehmer's `τ(p) ≠ 0` enters
one of them only, `phases16`: the linear independence over `ℚ` of `π` and `Δ`'s angles at distinct primes. Here the other fifteen
are one statement, `ShtukaPictureButPhases`, with the field types of `ShtukaPicture` word for word.

* `shtukaPicture_iff`: the picture is exactly the fifteen fields and the phases.
* `picture_but_phases_of_published`: **the fifteen fields for the rank-16 lattices `E₈ ⊕ E₈` and `D₁₆⁺`, with no Lehmer
  hypothesis**, on constantterm/gln's three accepted statements and Chenevier–Lannes's published Théorème V.2.2. Rank 8 woven,
  pure photon and on its rungs; rank 16's photon woven, rank 16 woven, its spectrum, its cusp on the photon's side, its gap;
  `Δ`'s touch at a real angle with algebraic phase and its roots on the spin circle at `Re s = ½`; ERH (OpenAI's, compiled
  here), the zeros of `ζ` touching at every prime and on their ladder of lines, the Hecke and Artin strips; the Dirichlet twists
  mod 5040 (the GRH root, grh-compact's).
* `shtuka_picture_of_phases`: the whole picture from the same inputs and the phases field alone.
-/

set_option autoImplicit false

namespace RH.TreeStitch.PictureButPhases

open RH.PhaseIndependence.Shtuka
open RH.GluedGenus RH.Rank16Holonomy RH.ShtukaFamily RH.PhaseIndependence RH.TouchStep
open RH.ShtukaRungs (satake satake_facts e8_rung_on_genus half_on_both_sides)
open RH.OpenAIERH.Tensor (kerrRm rungMass rungSpin rung_horizons)
open OAI.NumberTheory.ExtendedRiemannHypothesis (CriticalLine GainLowerBound HeckeCriticalStrip ArtinCriticalStrip
  critical_line_of_comparison hasDigitPrimes arithmeticBound heckeCriticalStrip_of_criticalLine
  artinCriticalStrip_of_criticalLine)
open scoped Real

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- **The shtuka picture without its phases field**: the fifteen other fields of `ShtukaPicture`, with their types word for word. -/
structure ShtukaPictureButPhases (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) : Prop where
  /-- Rank 8 is woven (unconditional). -/
  woven8 : GlobalHolonomy rank8
  /-- Rank 8 is pure photon, in touch form (unconditional). -/
  photon8 : ∀ f a, IsHeckeEigen rank8 f a → ∀ p : ℕ, p.Prime →
    a p = photonCount 8 p ∧
    (a p : ℝ) = (p : ℝ) ^ 3 * (2 + 2 * Real.cosh (2 * touch ((p : ℝ) + 1)) +
      2 * Real.cosh (4 * touch ((p : ℝ) + 1)) + 2 * Real.cosh (6 * touch ((p : ℝ) + 1)))
  /-- The rung-8 ladders are the touch (unconditional). -/
  rung8 : ∀ p : ℕ, p.Prime →
    (p : ℝ) ^ rotationPlanes 8 * (ladder 7 (Real.sqrt p) + ladder 1 (Real.sqrt p)) =
      (p : ℝ) ^ 3 * (2 + 2 * Real.cosh (2 * touch ((p : ℝ) + 1)) +
        2 * Real.cosh (4 * touch ((p : ℝ) + 1)) + 2 * Real.cosh (6 * touch ((p : ℝ) + 1)))
  /-- Rank 16's photon is woven. -/
  photonWoven16 : HasGaloisRep (rank16 nbrOdd).rank (fun p => (photonCount (8 * 2) p : ℚ))
  /-- Rank 16 is woven. -/
  woven16 : GlobalHolonomy (rank16 nbrOdd)
  /-- Rank 16's spectrum at every odd prime. -/
  spectrum16 : CLSpectrum nbrOdd
  /-- The cusp stays on the photon's side. -/
  photonSide16 : ∀ p : ℕ, p.Prime →
    (tau p : ℝ) ≤ 2 * Real.sqrt ((p ^ 11 : ℕ) : ℝ) * Real.cosh (touch (((p ^ 11 : ℕ) : ℝ) + 1))
  /-- Rank 16's gap from Deligne's touch. -/
  massGap16 : ∀ p : ℕ, p.Prime →
    (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 ≤ (gap16 p : ℝ) ∧
      0 < (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2
  /-- `Δ`'s matter touches at a real angle with algebraic phase. -/
  matterTouch16 : ∀ p : ℕ, p.Prime →
    (tau p : ℝ) = 2 * Real.sqrt ((p ^ 11 : ℕ) : ℝ) * Real.cos (deltaAngle p) ∧
      Complex.exp ((deltaAngle p : ℂ) * Complex.I) ∈ ℚ̄
  /-- `Δ`'s roots on the spin circle of rung `p¹¹ + 1`, at `Re s = ½`. -/
  spinCircle16 : ∀ p : ℕ, p.Prime →
    (∀ x : ℂ, x ^ 2 - (tau p : ℂ) * x + ((p ^ 11 : ℕ) : ℂ) =
      (x - satake (p ^ 11) (deltaAngle p)) * (x - (starRingEnd ℂ) (satake (p ^ 11) (deltaAngle p)))) ∧
    ‖satake (p ^ 11) (deltaAngle p)‖ = 2 * rungSpin (((p ^ 11 : ℕ) : ℝ) + 1) ∧
    (starRingEnd ℂ) (satake (p ^ 11) (deltaAngle p)) = ((p ^ 11 : ℕ) : ℂ) / satake (p ^ 11) (deltaAngle p) ∧
    ∃ s : ℂ, s.re = 1 / 2 ∧ satake (p ^ 11) (deltaAngle p) = ((p ^ 11 : ℕ) : ℂ) ^ s
  /-- ERH at every number field. -/
  criticalLine : RH.OpenAIERH.CriticalLine
  /-- The zeros of `ζ` touch at every prime. -/
  zerosTouch : ZerosTouch
  /-- The photon's zeros on its ladder of lines `Re s = j + ½`. -/
  zeroLines : ∀ (j : ℕ) (s : ℂ), riemannZeta (s - j) = 0 → (j : ℝ) < s.re → s.re < j + 1 → s.re = j + 1 / 2
  /-- The Hecke and Artin strips. -/
  strips : HeckeCriticalStrip ∧ ArtinCriticalStrip
  /-- The Dirichlet twists mod 5040 have no `L`-zero right of the line. -/
  twists : ∀ (χ : DirichletCharacter ℂ 5040) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) →
    DirichletCharacter.LFunction χ s ≠ 0

/-- The phases field of `ShtukaPicture`: `π` and `Δ`'s angles at distinct primes are linearly independent over `ℚ`. -/
def Phases : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : ι → ℕ), (∀ j, (p j).Prime) → Function.Injective p →
    LinearIndependent ℚ (fun o : Option ι => Option.elim o π (fun j => deltaAngle (p j)))

/-- **The picture is the fifteen fields and the phases.** -/
theorem shtukaPicture_iff (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) :
    ShtukaPicture nbrOdd ↔ ShtukaPictureButPhases nbrOdd ∧ Phases := by
  constructor
  · intro h
    exact ⟨{ woven8 := h.woven8, photon8 := h.photon8, rung8 := h.rung8, photonWoven16 := h.photonWoven16,
             woven16 := h.woven16, spectrum16 := h.spectrum16, photonSide16 := h.photonSide16, massGap16 := h.massGap16,
             matterTouch16 := h.matterTouch16, spinCircle16 := h.spinCircle16, criticalLine := h.criticalLine,
             zerosTouch := h.zerosTouch, zeroLines := h.zeroLines, strips := h.strips, twists := h.twists },
      fun ι _ p hp hinj => h.phases16 ι p hp hinj⟩
  · rintro ⟨h, hph⟩
    exact { woven8 := h.woven8, photon8 := h.photon8, rung8 := h.rung8, photonWoven16 := h.photonWoven16,
            woven16 := h.woven16, spectrum16 := h.spectrum16, photonSide16 := h.photonSide16, massGap16 := h.massGap16,
            matterTouch16 := h.matterTouch16, spinCircle16 := h.spinCircle16, phases16 := fun ι _ p hp hinj => hph ι p hp hinj,
            criticalLine := h.criticalLine, zerosTouch := h.zerosTouch, zeroLines := h.zeroLines, strips := h.strips,
            twists := h.twists }

/-- **The fifteen fields of the rank-16 lattices' shtuka picture, with no Lehmer hypothesis**, on constantterm/gln's three
accepted statements and Chenevier–Lannes's published Théorème V.2.2. -/
theorem picture_but_phases_of_published (hG : RH.GLnGalois.LanglandsGroup) (hR : RH.GLnGalois.EigenformRepresentation)
    (hT : RH.GLnGalois.RepresentationRamanujan) (hCL : RH.TreeStitch.ChenevierLannes.ChenevierLannesV22) :
    ShtukaPictureButPhases RH.D16Rung.genusNbr := by
  have hC : CountCL RH.D16Rung.genusNbr := RH.TreeStitch.ChenevierLannes.countCL_of_chenevierLannes hCL
  have hW : WardBalanced16 RH.D16Rung.genusNbr := RH.WittSixteen.wardBalanced16
  have hDB : DeligneBound := RH.GLnGalois.deligneBound_of_gln hR hT
  have hSp : CLSpectrum RH.D16Rung.genusNbr := clSpectrum_of_count RH.D16Rung.genusNbr hW hC
  have hcl : RH.OpenAIERH.CriticalLine := RH.ProofStitch.criticalLine_openai
  exact
    { woven8 := rank8_photon.1
      photon8 := rank8_photon.2
      rung8 := fun _ hp => rank8_rung_touch hp
      photonWoven16 := photon_woven (shtukaTwo RH.D16Rung.genusNbr hSp) (by norm_num)
      woven16 := (rank16_woven RH.D16Rung.genusNbr hW hC 2 (RH.GLnGalois.deligneDelta_of_gln hG hR 2)).1
      spectrum16 := hSp
      photonSide16 := fun _ hp => rank16_cusp_below_photon RH.D16Rung.genusNbr hSp hp
      massGap16 := fun _ hp => gap16_of_deligne hDB hp
      matterTouch16 := fun _ hp => delta_touch_of_deligne hDB hp
      spinCircle16 := fun _ hp => delta_on_spin_circle hDB hp
      criticalLine := hcl
      zerosTouch := zerosTouch_of_rh (riemannHypothesis_of_criticalLine hcl)
      zeroLines := fun j s hz h0 h1 => photon_zero_lines (riemannHypothesis_of_criticalLine hcl) j s hz h0 h1
      strips := strips_of_criticalLine hcl
      twists := twists_of_grhRoot RH.ProofStitch.grhRoot }

/-- The whole picture from the same inputs and the phases field alone. -/
theorem shtuka_picture_of_phases (hG : RH.GLnGalois.LanglandsGroup) (hR : RH.GLnGalois.EigenformRepresentation)
    (hT : RH.GLnGalois.RepresentationRamanujan) (hCL : RH.TreeStitch.ChenevierLannes.ChenevierLannesV22) (hph : Phases) :
    ShtukaPicture RH.D16Rung.genusNbr :=
  (shtukaPicture_iff _).2 ⟨picture_but_phases_of_published hG hR hT hCL, hph⟩

/-- Lehmer gives the phases, on gln's Deligne bound. -/
theorem phases_of_lehmer (hR : RH.GLnGalois.EigenformRepresentation) (hT : RH.GLnGalois.RepresentationRamanujan)
    (hL : LehmerTau) : Phases :=
  fun _ _ p hp hinj => RH.TreeStitch.LinksGlnShtuka.delta_phases_of_gln hR hT hL p hp hinj

end RH.TreeStitch.PictureButPhases

#print axioms RH.TreeStitch.PictureButPhases.shtukaPicture_iff
#print axioms RH.TreeStitch.PictureButPhases.picture_but_phases_of_published
#print axioms RH.TreeStitch.PictureButPhases.shtuka_picture_of_phases
#print axioms RH.TreeStitch.PictureButPhases.phases_of_lehmer
