import Vendor.Whole.Dec29.DeuringCount.LatticeProof
import Vendor.Whole.Dec29.DeuringQ.AutBound
import Vendor.Whole.Dec29.DeuringQ.Orientation

/-!
# The lattice classification of the lifts over `F`, for the traces prime to `p`

Tom, 2026-12-29: "Prove TowerShape". Plan: `dag/plans/2026-12-29_towershape_deuringq_found.md`.

`RH.DeuringCount.LatticeProof` over a finite field `F` of characteristic `p ≥ 5`, `q = #F`, for `t² < 4q` with `p ∤ t`.
Fix `n = nOfQ p q t`, `s = t + 2n`, `m = n² + tn + q`, `σ : Ω ≃ ℂ`.

* **`oneMultiplierF_of_multiplierMemMaximalF`**: every class of trace `t` has a lift whose `β'` is `z ↦ a₀ z` for one
  `a₀`. Two multipliers are roots of `X² − sX + m`; if they differ, `σ⁻¹(a) − n` and `σ⁻¹(a₀) − n` are the two roots of
  `X² − tX + q`, both in the maximal ideal of the one place (`multiplierMemMaximalF`), so their sum `t` is, so `p ∣ t`
  (`RH.DeuringCount.dvd_of_intCast_mem_nonunits`), which is excluded. No swap is needed (over `𝔽_p` it served `t = 0`);
* **`deuringLatticeF_of_oneMultiplierF`**: `ι ω` is the reduced form of the lattice of the lift
  (`RH.DeuringCount.exists_reducedForm`), of discriminant `s² − 4m = t² − 4q`; equal forms give lifts isomorphic
  compatibly with `β'` (`jLattice_eq_of_form_eq`, `exists_liftIso`); `formAut ≤ #Aut_F` (`formAut_le_card_autF`);
* **`deuringLatticeF`**, **`deuringInjectionF`**: with no hypothesis.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open WeierstrassCurve
open RH.DeuringCount (kbar Omega place LiftAt IsReducedForm formAut nonempty_omega_ringEquiv_complex add_mem_nonunits
  dvd_of_intCast_mem_nonunits exists_reducedForm jLattice_eq_of_form_eq jLattice_of_formAut_four jLattice_of_formAut_six
  exists_liftIso Homothetic)

open scoped Classical

namespace RH.DeuringQ

variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p]
  [Algebra F (kbar p)] [Algebra.IsAlgebraic F (kbar p)]

/-- **One multiplier for all classes of a trace prime to `p`.** -/
def OneMultiplierF : Prop :=
  ∀ t : ℤ, t ^ 2 < 4 * (Fintype.card F : ℤ) → ¬ (p : ℤ) ∣ t →
    ∃ (σ : Omega p ≃+* ℂ) (a₀ : ℂ), ∀ ω : ClsF F, traceClsF F ω = t →
      ∃ L : LiftAt p ((curveF F ω.out).baseChange (kbar p)) (frobShiftF p F ω.out (nOfQ p (Fintype.card F) t)),
        L.HasMultiplier σ a₀

theorem frobShiftF_charPoly_apply (h5 : 5 ≤ p) (x : ModelF F) (n : ℤ) (P) :
    frobShiftF p F x n (frobShiftF p F x n P) + mOfQ (Fintype.card F) (traceF F x) n • P =
      (traceF F x + 2 * n) • frobShiftF p F x n P := by
  haveI := isElliptic_curveF p F h5 x
  exact frobShiftF_charPoly' p F x n P

/-- **(O2) gives one multiplier**, for the traces prime to `p`. -/
theorem oneMultiplierF_of_multiplierMemMaximalF (h5 : 5 ≤ p) (hO2 : MultiplierMemMaximalF p F) :
    OneMultiplierF p F := by
  intro t ht hpt
  obtain ⟨σ⟩ := nonempty_omega_ringEquiv_complex p
  refine ⟨σ, ?_⟩
  set n := nOfQ p (Fintype.card F) t with hn
  set s : ℤ := t + 2 * n with hs
  set m : ℤ := mOfQ (Fintype.card F) t n with hm
  -- every class has a lift with a multiplier, a root of `X² − sX + m`
  have hlift : ∀ ω : ClsF F, traceClsF F ω = t →
      ∃ (L : LiftAt p ((curveF F ω.out).baseChange (kbar p)) (frobShiftF p F ω.out n)) (a : ℂ),
        L.HasMultiplier σ a ∧ a ^ 2 - s * a + m = 0 := by
    intro ω hω
    have hx : traceF F ω.out = t := hω
    obtain ⟨L⟩ := exists_liftAtF p F h5 ht hpt ω.out hx
    have hchar : ∀ P, frobShiftF p F ω.out n (frobShiftF p F ω.out n P) + m • P =
        s • frobShiftF p F ω.out n P := by
      intro P
      have := frobShiftF_charPoly_apply p F h5 ω.out n P
      rwa [hx] at this
    obtain ⟨Λ, C, hC, a, ha, -, hpoly⟩ := L.exists_multiplier σ s m hchar
    exact ⟨L, a, ⟨Λ, C, hC, ha⟩, hpoly⟩
  by_cases hne : ∃ ω₀ : ClsF F, traceClsF F ω₀ = t
  swap
  · exact ⟨0, fun ω hω => absurd ⟨ω, hω⟩ hne⟩
  obtain ⟨ω₀, h₀⟩ := hne
  obtain ⟨L₀, a₀, hL₀, hpoly₀⟩ := hlift ω₀ h₀
  refine ⟨a₀, fun ω hω => ?_⟩
  obtain ⟨L, a, hL, hpoly⟩ := hlift ω hω
  have hfac : (a - a₀) * (a + a₀ - s) = 0 := by linear_combination hpoly - hpoly₀
  rcases mul_eq_zero.1 hfac with h | h
  · have : a = a₀ := sub_eq_zero.1 h
    exact ⟨L, this ▸ hL⟩
  · exfalso
    have ha : a = s - a₀ := by linear_combination h
    have r₀ := hO2 ω₀.out n L₀ σ a₀ hL₀
    have r := hO2 ω.out n L σ a hL
    have hsum := add_mem_nonunits r r₀
    have e : σ.symm a - n + (σ.symm a₀ - n) = (t : Omega p) := by
      rw [ha, map_sub, map_intCast, hs]; push_cast; ring
    rw [e] at hsum
    exact hpt (dvd_of_intCast_mem_nonunits hsum)

/-- **One multiplier gives the lattice classification of the lifts.** -/
theorem deuringLatticeF_of_oneMultiplierF (h5 : 5 ≤ p) (hM : OneMultiplierF p F) : DeuringLatticeF p F := by
  intro t ht hpt
  obtain ⟨σ, a₀, hall⟩ := hM t ht hpt
  set n := nOfQ p (Fintype.card F) t with hn
  set s : ℤ := t + 2 * n with hs
  set m : ℤ := mOfQ (Fintype.card F) t n with hm
  choose L hL using hall
  unfold RH.DeuringCount.LiftAt.HasMultiplier at hL
  choose Λ C hC ha using hL
  have hD : 4 * m - s ^ 2 = 4 * (Fintype.card F : ℤ) - t ^ 2 := by simp only [hm, hs, mOfQ]; ring
  have hdisc : s ^ 2 < 4 * m := by linarith
  have hspec : ∀ ω (h : traceClsF F ω = t),
      (∀ l ∈ (Λ ω h).lattice, a₀ * l ∈ (Λ ω h).lattice) ∧ a₀ ^ 2 - s * a₀ + m = 0 := by
    intro ω h
    have hx : traceF F ω.out = t := h
    refine (L ω h).hasMultiplier_spec σ s m (fun P => ?_) (hC ω h) (ha ω h)
    have := frobShiftF_charPoly_apply p F h5 ω.out n P
    rwa [hx] at this
  have hform : ∀ ω (h : traceClsF F ω = t), ∃ (f : ℤ × ℤ × ℤ) (τ : UpperHalfPlane),
      IsReducedForm (4 * m - s ^ 2) f ∧
      (f.1 : ℂ) * τ ^ 2 + f.2.1 * τ + f.2.2 = 0 ∧ Homothetic (PeriodPair.ofTau τ) (Λ ω h) := fun ω h =>
    exists_reducedForm (Λ ω h) (hspec ω h).2 hdisc (hspec ω h).1
  choose f τ hred hroot hhom using hform
  have hred' : ∀ ω (h : traceClsF F ω = t), IsReducedForm (4 * (Fintype.card F : ℤ) - t ^ 2) (f ω h) :=
    fun ω h => hD ▸ hred ω h
  have hf0 : ∀ ω (h : traceClsF F ω = t), (f ω h).1 ≠ 0 := fun ω h => by
    have := (hred' ω h).1; omega
  let ι : ClsF F → ℤ × ℤ × ℤ := fun ω => if h : traceClsF F ω = t then f ω h else 0
  have hι : ∀ ω (h : traceClsF F ω = t), ι ω = f ω h := fun ω h => dif_pos h
  refine ⟨L, ι, ?_, ?_⟩
  · intro ω h
    rw [hι ω h]
    have hjΩ := (L ω h).j_eq_jLattice σ (hC ω h)
    refine ⟨hred' ω h, formAut_le_card_autF p F h5 hpt ω.out (f ω h) (hred' ω h) ?_ ?_⟩
    · intro h4
      rw [jLattice_of_formAut_four (hf0 ω h) h4 (hroot ω h) (hhom ω h)] at hjΩ
      have hJ : @WeierstrassCurve.j _ _ ((L ω h).E'.map (place p).V.subtype) (L ω h).isElliptic =
          ((1728 : ℤ) : Omega p) := by
        apply σ.injective; rw [hjΩ, map_intCast]; simp
      have := curve_j_eq_of_liftAt p F h5 ω.out (L ω h) 1728 hJ
      rw [this]; simp
    · intro h6
      rw [jLattice_of_formAut_six (hf0 ω h) h6 (hroot ω h) (hhom ω h)] at hjΩ
      have hJ : @WeierstrassCurve.j _ _ ((L ω h).E'.map (place p).V.subtype) (L ω h).isElliptic =
          ((0 : ℤ) : Omega p) := by
        apply σ.injective; rw [hjΩ, map_intCast, Int.cast_zero]
      have := curve_j_eq_of_liftAt p F h5 ω.out (L ω h) 0 hJ
      rw [this, Int.cast_zero]
  · intro ω₁ h₁ ω₂ h₂ he
    rw [hι ω₁ h₁, hι ω₂ h₂] at he
    have hj : (Λ ω₁ h₁).jLattice = (Λ ω₂ h₂).jLattice :=
      jLattice_eq_of_form_eq (hf0 ω₁ h₁) (hroot ω₁ h₁) (by rw [he]; exact hroot ω₂ h₂) (hhom ω₁ h₁) (hhom ω₂ h₂)
    exact exists_liftIso σ (L ω₁ h₁) (L ω₂ h₂) (hC ω₁ h₁) (hC ω₂ h₂) (ha ω₁ h₁) (ha ω₂ h₂) hj

/-- **The lattice classification over `F`**, for every trace prime to `p`, with no hypothesis. -/
theorem deuringLatticeF (h5 : 5 ≤ p) : DeuringLatticeF p F :=
  deuringLatticeF_of_oneMultiplierF p F h5 (oneMultiplierF_of_multiplierMemMaximalF p F h5 (multiplierMemMaximalF p F))

/-- **The injection of the `F`-classes of trace `t`, `p ∤ t`, into the reduced forms of discriminant `t² − 4q`.** -/
theorem deuringInjectionF (h5 : 5 ≤ p) : DeuringInjectionF p F :=
  deuringInjectionF_of_deuringLatticeF p F h5 (deuringLatticeF p F h5)

end RH.DeuringQ
