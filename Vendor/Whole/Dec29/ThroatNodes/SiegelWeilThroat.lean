import Vendor.Whole.Dec29.ThroatNodes.ConwayLeech
import Vendor.Whole.Dec14.ShtukaThree.ShtukaThree
import Vendor.Whole.Dec24.NiemeierClasses.AllRootClasses
import Vendor.Whole.Dec24.NiemeierClasses.FrameCert
import Vendor.Whole.Dec24.NiemeierClasses.NiemeierTheorem

/-!
# SiegelWeilThroat: the mass-weighted mean throat over the 24 Niemeier lattices is the Eisenstein throat

Tom 2026-12-29: "Prove Siegel–Weil throat. Mass-weighted mean throat over the 24 lattices = cosh^(−12) E₁₂(i/s); Leech sits (65520/691)Δ below".

The 24 even unimodular lattices of rank 24 are the tree's `RH.NiemeierClasses.classLat i` (pairwise non-isometric, `niemeierR_existsUnique`), each
weighted by `1/|Aut|`, `RH.ShtukaThree.aut24 i`, with total `Σ 1/|Aut| = siegelMass 24` (`sum_inv_aut24`) and `Σ r(1)/|Aut| = (65520/691)·siegelMass 24`
(`sum_roots_aut24`). `E₁₂` is Mathlib's normalised Eisenstein series of weight 12; the tree's `Θ_Leech` is `E₁₂ − (65520/691)Δ` by definition
(`RH.LeechLock.theta`, `lockConst_twelve`). With `s = e^{2a} + e^{2b}`:

* **`siegel_weil_theta`**: `Σ_i Θ_{L_i}(τ)/|Aut L_i| = siegelMass 24 · E₁₂(τ)` at every `τ` of the upper half plane: Siegel–Weil for the Niemeier genus as an
  identity of functions (the tree's `RH.ShtukaThree.siegel_weil` has it coefficient by coefficient below `q¹²`), from `lattice_theta`.
* **`nie_minus_leech`**: the throat over class `i` is the Leech throat plus `cosh(a − b)^{−12} r_i Δ(i/s)`, `r_i` the table's root count.
* **`mass_minus_leech`**: the mass-weighted mean throat is the Leech throat plus exactly `(65520/691) cosh(a − b)^{−12} Δ(i/s)`;
  **`leech_lt_mass`**: Leech is strictly below the mean.
* **`mass_throat_eisenstein`**: **the mass-weighted mean throat is `cosh(a − b)^{−12} E₁₂(i/s)`**: the integral throat times the Eisenstein series at the
  dual point. **`siegel_weil_throat`**: the statements together.

**What it teaches.** The theta lift of the genus is Eisenstein (Siegel–Weil), so the genus-averaged throat is the Eisenstein throat: no cusp form survives
the average. Each lattice departs from it by its cusp coefficient, `(r_i − 65520/691)` times `cosh(a − b)^{−12} Δ(i/s)`; the Leech lattice, with no roots,
has the most negative coefficient, `−65520/691`, and lies below the mean by exactly that much.

**What it does not say.** The weights are `1/|Aut|` from the tree's table of automorphism orders (`aut24`, Conway–Sloane's glue orders); that these are
the orders of the automorphism groups of `classLat i` is that table's citation, not proved here. The Galois side of `Δ` is not touched.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatNodes

open Real Complex ModularForm
open SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify
open SPPort.SpherePacking.Dim24 (EvenNormSq Unimodular leech_evenNormSq leech_unimodular)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- The throat over the `i`-th Niemeier lattice. -/
def nieThroat (i : Fin 24) (a b : ℝ) : ℝ := latThroat (RH.NiemeierClasses.latR (RH.NiemeierClasses.classLat i)) a b

/-- The mass-weighted mean throat over the 24 lattices: `(Σ_i T_i/|Aut L_i|) / siegelMass 24`. -/
def massThroat (a b : ℝ) : ℝ :=
  (∑ i : Fin 24, nieThroat i a b / (RH.ShtukaThree.aut24 i : ℝ)) / (RH.Rank24Ladder.siegelMass 24 : ℝ)

/-- Mathlib's normalised Eisenstein series of weight 12. -/
def E12 := ModularForm.E (k := 12) (by norm_num : 3 ≤ 12)

theorem goodN (i : Fin 24) : RH.NiemeierClasses.GoodLatN (RH.NiemeierClasses.classLat i) := RH.NiemeierClasses.classLat_goodLatN i

/-- The root count of the `i`-th lattice is the table's. -/
theorem rR_classLat (i : Fin 24) :
    RH.PlaneJoins.rR (RH.NiemeierClasses.latR (RH.NiemeierClasses.classLat i)) 1 = RH.ShtukaThree.roots24 i := by
  rw [RH.NiemeierClasses.rR_latR, (RH.NiemeierClasses.all_classes_rootSystem i).2.2.1, RH.ShtukaThree.roots24,
    RH.NiemeierClasses.class_rootCount]

/-- **`E₁₂ = Θ_Leech + (65520/691) Δ`**, the tree's definition of `Θ_Leech` read backwards. -/
theorem E12_apply (τ : UpperHalfPlane) :
    E12 τ = RH.LeechLock.ThetaLeech τ + 65520 / 691 * ModularForm.discriminant τ := by
  have h : RH.LeechLock.ThetaLeech τ = E12 τ - RH.LeechLock.lockConst 12 * ModularForm.discriminant τ := rfl
  rw [h, RH.LeechLock.lockConst_twelve]
  ring

theorem sum_inv_aut_real : ∑ i : Fin 24, (1 : ℝ) / (RH.ShtukaThree.aut24 i : ℝ) = (RH.Rank24Ladder.siegelMass 24 : ℝ) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) RH.ShtukaThree.sum_inv_aut24
  push_cast at h
  exact h

theorem sum_roots_aut_real :
    ∑ i : Fin 24, (RH.ShtukaThree.roots24 i : ℝ) / (RH.ShtukaThree.aut24 i : ℝ) = 65520 / 691 * (RH.Rank24Ladder.siegelMass 24 : ℝ) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) RH.ShtukaThree.sum_roots_aut24
  push_cast at h
  exact h

theorem siegelMass_pos : (0 : ℝ) < (RH.Rank24Ladder.siegelMass 24 : ℝ) := by
  rw [RH.Rank24Ladder.siegelMass_24]; norm_num

/-- **Siegel–Weil for the Niemeier genus, as functions**: `Σ_i Θ_{L_i}(τ)/|Aut L_i| = siegelMass 24 · E₁₂(τ)`. -/
theorem siegel_weil_theta (τ : UpperHalfPlane) :
    ∑ i : Fin 24, thetaSeriesUHP (RH.NiemeierClasses.latR (RH.NiemeierClasses.classLat i)) τ / (RH.ShtukaThree.aut24 i : ℂ) =
      (RH.Rank24Ladder.siegelMass 24 : ℂ) * E12 τ := by
  have h1 : ∀ i : Fin 24, thetaSeriesUHP (RH.NiemeierClasses.latR (RH.NiemeierClasses.classLat i)) τ / (RH.ShtukaThree.aut24 i : ℂ) =
      RH.LeechLock.ThetaLeech τ * (1 / (RH.ShtukaThree.aut24 i : ℂ)) +
        ModularForm.discriminant τ * ((RH.ShtukaThree.roots24 i : ℂ) / (RH.ShtukaThree.aut24 i : ℂ)) := fun i => by
    rw [RH.PlaneJoins.lattice_theta (RH.NiemeierClasses.evenNormSq_latR (goodN i)) (RH.NiemeierClasses.unimodular_latR (goodN i)) τ,
      rR_classLat]
    ring
  have hinv : ∑ i : Fin 24, (1 : ℂ) / (RH.ShtukaThree.aut24 i : ℂ) = (RH.Rank24Ladder.siegelMass 24 : ℂ) := by
    have h := congrArg (fun q : ℚ => (q : ℂ)) RH.ShtukaThree.sum_inv_aut24
    push_cast at h
    exact h
  have hroots : ∑ i : Fin 24, (RH.ShtukaThree.roots24 i : ℂ) / (RH.ShtukaThree.aut24 i : ℂ) =
      65520 / 691 * (RH.Rank24Ladder.siegelMass 24 : ℂ) := by
    have h := congrArg (fun q : ℚ => (q : ℂ)) RH.ShtukaThree.sum_roots_aut24
    push_cast at h
    exact h
  simp only [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hinv, hroots, E12_apply]
  ring

/-- **Each lattice against Leech**: `T_i − T_Leech = cosh(a − b)^{−12} r_i Δ(i/s)`. -/
theorem nie_minus_leech (i : Fin 24) (a b : ℝ) :
    nieThroat i a b - leechThroat a b = (Real.cosh (a - b))⁻¹ ^ 12 * (RH.ShtukaThree.roots24 i : ℝ) * deltaR a b := by
  unfold nieThroat
  rw [lat_minus_leech (RH.NiemeierClasses.evenNormSq_latR (goodN i)) (RH.NiemeierClasses.unimodular_latR (goodN i)) a b, rR_classLat]

/-- **The mean throat is Leech plus `(65520/691) cosh(a − b)^{−12} Δ(i/s)`.** -/
theorem mass_minus_leech (a b : ℝ) :
    massThroat a b - leechThroat a b = 65520 / 691 * (Real.cosh (a - b))⁻¹ ^ 12 * deltaR a b := by
  have hM := siegelMass_pos
  set C : ℝ := (Real.cosh (a - b))⁻¹ ^ 12
  have hT : ∀ i : Fin 24, nieThroat i a b / (RH.ShtukaThree.aut24 i : ℝ) =
      leechThroat a b * (1 / (RH.ShtukaThree.aut24 i : ℝ)) +
        C * deltaR a b * ((RH.ShtukaThree.roots24 i : ℝ) / (RH.ShtukaThree.aut24 i : ℝ)) := fun i => by
    have := nie_minus_leech i a b
    rw [show nieThroat i a b = leechThroat a b + C * (RH.ShtukaThree.roots24 i : ℝ) * deltaR a b by linarith]
    ring
  unfold massThroat
  simp only [hT]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_inv_aut_real, sum_roots_aut_real]
  field_simp
  ring

/-- **Leech is strictly below the mean.** -/
theorem leech_lt_mass (a b : ℝ) : leechThroat a b < massThroat a b := by
  have h := mass_minus_leech a b
  have hD := deltaR_pos a b
  have hC : 0 < (Real.cosh (a - b))⁻¹ := inv_pos.2 (Real.cosh_pos _)
  have : 0 < 65520 / 691 * (Real.cosh (a - b))⁻¹ ^ 12 * deltaR a b := by positivity
  linarith

/-- The Leech throat as `cosh(a − b)^{−12} Θ_Leech(i/s)`. -/
theorem leech_theta_value (a b : ℝ) :
    (leechThroat a b : ℂ) = (((Real.cosh (a - b))⁻¹ ^ 12 : ℝ) : ℂ) * RH.LeechLock.ThetaLeech (dualPt a b) := by
  have h := (lat_throat_hasSum leech_evenNormSq leech_unimodular a b).2
  rw [RH.PlaneJoins.rR_leech_one, ← leechThroat_eq] at h
  rw [h]
  push_cast
  ring

/-- **The mass-weighted mean throat is the Eisenstein throat**: `cosh(a − b)^{−12} E₁₂(i/s)`. -/
theorem mass_throat_eisenstein (a b : ℝ) :
    (massThroat a b : ℂ) = (((Real.cosh (a - b))⁻¹ ^ 12 : ℝ) : ℂ) * E12 (dualPt a b) := by
  have h1 : massThroat a b = leechThroat a b + 65520 / 691 * (Real.cosh (a - b))⁻¹ ^ 12 * deltaR a b := by
    linarith [mass_minus_leech a b]
  rw [h1, E12_apply, discriminant_dual]
  push_cast
  rw [leech_theta_value]
  push_cast
  ring

/-- **Siegel–Weil, on the throat**: the genus average of the theta series is `siegelMass 24 · E₁₂`; the mass-weighted mean throat over the 24
lattices is `cosh(a − b)^{−12} E₁₂(i/s)`; the Leech throat lies exactly `(65520/691) cosh(a − b)^{−12} Δ(i/s)` below it, and strictly. -/
theorem siegel_weil_throat (a b : ℝ) :
    (∀ τ : UpperHalfPlane, ∑ i : Fin 24, thetaSeriesUHP (RH.NiemeierClasses.latR (RH.NiemeierClasses.classLat i)) τ /
        (RH.ShtukaThree.aut24 i : ℂ) = (RH.Rank24Ladder.siegelMass 24 : ℂ) * E12 τ) ∧
      (massThroat a b : ℂ) = (((Real.cosh (a - b))⁻¹ ^ 12 : ℝ) : ℂ) * E12 (dualPt a b) ∧
      massThroat a b - leechThroat a b = 65520 / 691 * (Real.cosh (a - b))⁻¹ ^ 12 * deltaR a b ∧
      leechThroat a b < massThroat a b :=
  ⟨siegel_weil_theta, mass_throat_eisenstein a b, mass_minus_leech a b, leech_lt_mass a b⟩

end RH.ThroatNodes
