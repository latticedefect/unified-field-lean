import Vendor.Whole.Dec29.ThroatNodes.SiegelWeilThroat
import Vendor.Whole.Dec29.GLnGalois.Bound
import Vendor.Whole.Dec29.GLnGalois.Representation

/-!
# GaloisThroat: the roots' imprint on the throat is the Frobenius trace of `Δ`'s Galois representation

Tom 2026-12-29: "and then the galois side".

**Searched first, the whole tree.** The Galois side of `Δ` is in `Vendor/Whole/Dec29/GLnGalois/` (2026-12-29): `RH.GLnGalois.isEigenform_delta` (no
hypothesis: `Δ` is an eigenform of weight 12 with eigenvalues `τ(p)/p^{11/2}`); `deligneDelta_of_gln`, Deligne's continuous 2-dimensional `ℓ`-adic
representation of `Gal(ℚ̄/ℚ)` with Frobenius traces `τ(p)` outside a finite set, at every `ℓ` (the tree's `RH.Rank16Holonomy.DeligneDelta`); and
`deligneBound_of_gln`, `|τ(p)| ≤ 2p^{11/2}` at every prime (`RH.Rank16Holonomy.DeligneBound`). Both rest on three statements of constantterm/gln
(`LanglandsGroup`, `EigenformRepresentation`, `RepresentationRamanujan`, in `GLnGalois/Statement.lean`), which are not compiled in the tree and are
hypotheses wherever used; here too. The link between the record's `τ` and the coefficients of Mathlib's `Δ` is `RH.EtaExpansion.tauLink`.

For an even unimodular lattice `L ⊂ ℝ²⁴` (port form) with `r = r_L(1)` roots:

* **`lat_throat_shells`**: the throat over `L` is `Σ_m cosh(a − b)^{−12} r_L(m) e^{−2πm/s}`, shell by shell (generalising join 312's Leech case).
* **`throat_minus_leech_shells`**: its excess over the Leech throat is `Σ_m cosh(a − b)^{−12} (r_L(m) − r_Λ(m)) e^{−2πm/s}`.
* **`shell_tau`**: `r_L(m) − r_Λ(m) = r · τ(m)` for every `m ≥ 1`, in the integers, from `lattice_count`: the roots' imprint on each shell is the root
  count times Ramanujan's `τ`.
* **`shell_frobenius`**: on gln's statements, there is a continuous `ρ : Gal(ℚ̄/ℚ) → GL₂(ℚ̄_ℓ)` and a finite set `S` such that at every prime `p ∉ S`
  and every Frobenius `σ` at `p`, `r_L(p) − r_Λ(p) = r · tr ρ(σ)`: **the imprint of the roots on the `p`-th shell of the throat is `r` times the trace of
  Frobenius in `Δ`'s Galois representation**.
* **`shell_deligne`**: on gln's statements, `|r_L(p) − r_Λ(p)| ≤ 2 r p^{11/2}` at every prime.
* **`galois_throat`**: the statements together.

**What it teaches.** The throat over a rank-24 lattice is automorphic data (join 347: Eisenstein plus `r` times the cusp form `Δ`), and the cusp part
is Galois data: each prime shell's departure from Leech is the trace of a Frobenius element, `r` times over. The Leech lattice is the one lattice of
rank 24 on which the Galois representation of `Δ` leaves no imprint at all.

**What it does not say.** The Galois representation and Deligne's bound are not proved in the tree; they come from constantterm/gln's three named
statements, here as hypotheses. `shell_tau` and the shell expansions use none.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatNodes

open Real Complex RH.LeechLattice
open SPPort.SpherePacking.Dim24 (EvenNormSq Unimodular leech_evenNormSq leech_unimodular)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

section Lattice

variable {L : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) (hU : Unimodular L)
include hE hU

/-- **The throat over `L`, shell by shell**: `Σ_m cosh(a − b)^{−12} r_L(m) e^{−2πm/s}`. -/
theorem lat_throat_shells (a b : ℝ) :
    HasSum (fun m : ℕ => (Real.cosh (a - b))⁻¹ ^ 12 * ((RH.PlaneJoins.rR L m : ℝ) * Real.exp (-2 * π * m / latS a b))) (latThroat L a b) := by
  set C : ℝ := (Real.cosh (a - b))⁻¹ ^ 12
  have hq := (RH.PlaneJoins.hasSum_theta_real hE hU (dualPt a b)).mul_left (C : ℂ)
  have hq' : HasSum (fun m : ℕ => ((C * ((RH.PlaneJoins.rR L m : ℝ) * Real.exp (-2 * π * m / latS a b)) : ℝ) : ℂ))
      ((C : ℂ) * SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify.thetaSeriesUHP L (dualPt a b)) := by
    refine hq.congr_fun fun m => ?_
    rw [smul_eq_mul, dualPt_coe, qParam_dual]
    push_cast; ring
  have hv : (latThroat L a b : ℂ) = (C : ℂ) * SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify.thetaSeriesUHP L (dualPt a b) := by
    rw [(lat_throat_hasSum hE hU a b).2, RH.PlaneJoins.lattice_theta hE hU (dualPt a b)]
  rw [← hv] at hq'
  exact Complex.hasSum_ofReal.1 hq'

/-- **The excess over Leech, shell by shell.** -/
theorem throat_minus_leech_shells (a b : ℝ) :
    HasSum (fun m : ℕ => (Real.cosh (a - b))⁻¹ ^ 12 * (((RH.PlaneJoins.rR L m : ℝ) - RH.PlaneJoins.rR Λ m) * Real.exp (-2 * π * m / latS a b)))
      (latThroat L a b - leechThroat a b) := by
  have h := (lat_throat_shells hE hU a b).sub (lat_throat_shells leech_evenNormSq leech_unimodular a b)
  rw [← leechThroat_eq] at h
  refine h.congr_fun fun m => ?_
  ring

/-- **The roots' imprint on each shell is `r · τ(m)`**: `r_L(m) − r_Λ(m) = r_L(1) τ(m)` for `m ≥ 1`. -/
theorem shell_tau {m : ℕ} (hm : 0 < m) :
    (RH.PlaneJoins.rR L m : ℤ) - RH.PlaneJoins.rR Λ m = RH.PlaneJoins.rR L 1 * RH.Rank16Holonomy.tau m := by
  have h1 := RH.PlaneJoins.lattice_count hE hU m
  have h2 := RH.PlaneJoins.lattice_count leech_evenNormSq leech_unimodular m
  rw [RH.PlaneJoins.rR_leech_one] at h2
  have ht : (RH.Rank16Holonomy.tau m : ℂ) = RH.LeechLock.tau m := RH.EtaExpansion.tauLink m hm
  have h3 : (((RH.PlaneJoins.rR L m : ℤ) - RH.PlaneJoins.rR Λ m : ℤ) : ℂ) =
      ((RH.PlaneJoins.rR L 1 * RH.Rank16Holonomy.tau m : ℤ) : ℂ) := by
    push_cast
    rw [h1, h2, ht]
    ring
  exact_mod_cast h3

/-- **Deligne on the shells**: on constantterm/gln's statements, `|r_L(p) − r_Λ(p)| ≤ 2 r_L(1) p^{11/2}` at every prime. -/
theorem shell_deligne (hR : RH.GLnGalois.EigenformRepresentation) (hT : RH.GLnGalois.RepresentationRamanujan) {p : ℕ} (hp : p.Prime) :
    |(RH.PlaneJoins.rR L p : ℝ) - RH.PlaneJoins.rR Λ p| ≤ 2 * (RH.PlaneJoins.rR L 1 : ℝ) * (p : ℝ) ^ ((11 : ℝ) / 2) := by
  have h := shell_tau hE hU hp.pos
  have hd := RH.GLnGalois.deligneBound_of_gln hR hT p hp
  have h' : (RH.PlaneJoins.rR L p : ℝ) - RH.PlaneJoins.rR Λ p = (RH.PlaneJoins.rR L 1 : ℝ) * (RH.Rank16Holonomy.tau p : ℝ) := by
    exact_mod_cast h
  rw [h', abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  calc (RH.PlaneJoins.rR L 1 : ℝ) * |(RH.Rank16Holonomy.tau p : ℝ)| ≤ (RH.PlaneJoins.rR L 1 : ℝ) * (2 * (p : ℝ) ^ ((11 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
    _ = _ := by ring

/-- **The roots' imprint on the `p`-th shell is `r` times the trace of Frobenius in `Δ`'s Galois representation**, on constantterm/gln's
statements. -/
theorem shell_frobenius (hG : RH.GLnGalois.LanglandsGroup) (hR : RH.GLnGalois.EigenformRepresentation) (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (ρ : Field.absoluteGaloisGroup ℚ →* @Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ) (instDecidableEqFin 2) (Fin.fintype 2) _) (S : Finset ℕ),
      Continuous (fun σ => (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) ∧
      ∀ p, p.Prime → p ∉ S → ∀ σ, RH.GluedGenus.IsFrobeniusAt σ p →
        algebraMap ℚ (PadicAlgCl ℓ) ((((RH.PlaneJoins.rR L p : ℤ) - RH.PlaneJoins.rR Λ p : ℤ)) : ℚ) =
          (RH.PlaneJoins.rR L 1 : PadicAlgCl ℓ) * Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) := by
  obtain ⟨ρ, S, hc, htr⟩ := RH.GLnGalois.deligneDelta_of_gln hG hR ℓ
  refine ⟨ρ, S, hc, fun p hp hS σ hσ => ?_⟩
  rw [htr p hp hS σ hσ, shell_tau hE hU hp.pos]
  push_cast
  simp [map_intCast]

/-- **The Galois side of the throat**, assembled: shell by shell the throat over `L` exceeds the Leech throat by `r τ(m)` per shell; on constantterm/gln's
statements each prime shell's excess is `r` times a Frobenius trace of `Δ`'s `ℓ`-adic representation and at most `2 r p^{11/2}`. -/
theorem galois_throat (hG : RH.GLnGalois.LanglandsGroup) (hR : RH.GLnGalois.EigenformRepresentation)
    (hT : RH.GLnGalois.RepresentationRamanujan) (a b : ℝ) (ℓ : ℕ) [Fact ℓ.Prime] :
    HasSum (fun m : ℕ => (Real.cosh (a - b))⁻¹ ^ 12 * (((RH.PlaneJoins.rR L m : ℝ) - RH.PlaneJoins.rR Λ m) * Real.exp (-2 * π * m / latS a b)))
        (latThroat L a b - leechThroat a b) ∧
      (∀ m : ℕ, 0 < m → (RH.PlaneJoins.rR L m : ℤ) - RH.PlaneJoins.rR Λ m = RH.PlaneJoins.rR L 1 * RH.Rank16Holonomy.tau m) ∧
      (∀ p : ℕ, p.Prime →
        |(RH.PlaneJoins.rR L p : ℝ) - RH.PlaneJoins.rR Λ p| ≤ 2 * (RH.PlaneJoins.rR L 1 : ℝ) * (p : ℝ) ^ ((11 : ℝ) / 2)) ∧
      ∃ (ρ : Field.absoluteGaloisGroup ℚ →* @Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ) (instDecidableEqFin 2) (Fin.fintype 2) _) (S : Finset ℕ),
        Continuous (fun σ => (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) ∧
        ∀ p, p.Prime → p ∉ S → ∀ σ, RH.GluedGenus.IsFrobeniusAt σ p →
          algebraMap ℚ (PadicAlgCl ℓ) ((((RH.PlaneJoins.rR L p : ℤ) - RH.PlaneJoins.rR Λ p : ℤ)) : ℚ) =
            (RH.PlaneJoins.rR L 1 : PadicAlgCl ℓ) * Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) :=
  ⟨throat_minus_leech_shells hE hU a b, fun _ hm => shell_tau hE hU hm, fun _ hp => shell_deligne hE hU hR hT hp,
    shell_frobenius hE hU hG hR ℓ⟩

end Lattice

end RH.ThroatNodes
