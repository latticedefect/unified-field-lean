import Vendor.Whole.Jan01.CurveFluid.Modular
import Vendor.Whole.Dec30.BrandtCommute.EigenformEveryLevel
import Vendor.Whole.Dec29.RHPhysics.HeckeLattice
import Vendor.Whole.Dec31.RootTriangle.OneNode

/-!
# One set of speeds for a curve of prime conductor, at every prime: the eigenvalue of `B(ℓ)` is `ℓ + 1 − #E(𝔽_ℓ)`

**In plain words.** Take a prime `p` at which there is one wave, `dim S₂(Γ₀(p)) = 1` (the levels `11`, `17`, `19`; at `11` it is
`RH.RootTriangle.first_wave`), and an elliptic curve `E` over `ℚ` of conductor `p`. The network of supersingular curves in characteristic
`p` then has two nodes, and one vector `v` of sum zero on them is an eigenvector of the Hecke step `B(ℓ)` of every prime `ℓ ≠ p` at once
(`RH.BrandtCommute.eigenform_every_level`). **Its eigenvalue at `ℓ` is `ℓ + 1 − #E(𝔽_ℓ)`, the number `a_ℓ(E)` of the curve**
(`curve_speeds`). Nothing is checked prime by prime: the proof is the same at every `ℓ`.

**How.** Three theorems of the tree and one of OpenAI's:
1. every eigenvalue `μ` of `B(ℓ)` on a vector of sum zero is an eigenvalue of `T_ℓ` on `S₂(Γ₀(p))` (`RH.Physics.
   brandt_hecke_exact_every_level`, Jacquet–Langlands from the curves to the forms, through the toric part of `J₀(p)`);
2. OpenAI's modularity gives the form `f` of `E` on `Γ₀(p)`, first coefficient `1`, `ℓ`-th coefficient `ℓ + 1 − #E(𝔽_ℓ)` (`curve_form`);
3. the space is a line, so the eigenvector of `T_ℓ` for `μ` is a multiple of `f`, `T_ℓ f = μ f`, and the first coefficient of `T_ℓ f`
   is the `ℓ`-th of `f` (`qCoeff_heckeT_one`): `μ = a_ℓ(E)` (`curve_eigenvalue`).

**What it teaches.** At these levels Jacquet–Langlands in the direction the tree has (curves to forms) is already enough to put the
curve on the network: the network has room for one wave and the curve's form is the wave. The vector `v` is the curve, seen on the
supersingular points of characteristic `p`; each prime `ℓ` reads off its number of points `#E(𝔽_ℓ) = ℓ + 1 − a_ℓ` as how much `B(ℓ)`
stretches `v`.

**What it is not.** At a level with more than one wave (`37`, where `37a` and `37b` share the space) the step from "μ is an eigenvalue of
`T_ℓ`" to "μ is `E`'s eigenvalue" needs the converse direction of Jacquet–Langlands (every eigenform of the forms occurs on the curves,
with multiplicity) or multiplicity one on the network; neither is in the tree (`docs/record/jacquet-langlands.md`, "Open").

Used by name: `RH.BrandtCommute.eigenform_every_level`, `residue_isAlgebraic`, `B`, `Good`; `RH.Physics.brandt_hecke_exact_every_level`;
`RH.RootTriangle.waves_add_one`, `first_wave`; the Fermat tree's `ValuationSubring.charP_residueField_of_liesOverPrime`,
`isAlgClosed_residueField`, `CuspForm.heckeTLin`; Mathlib's `finrank_eq_one_iff_of_nonzero'`, `ModularFormClass.qExpansion_smul`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurveFluid

open CongruenceSubgroup ModularCurve Matrix

theorem qCoeff_smul {N : ℕ} (c : ℂ) (f : CuspForm (Gamma0 N) 2) (n : ℕ) :
    ModularFormClass.qCoeff ⇑(c • f) n = c * ModularFormClass.qCoeff f n := by
  unfold ModularFormClass.qCoeff
  have e : (⇑(c • f) : UpperHalfPlane → ℂ) = c • ⇑f := by ext; simp
  rw [e, UpperHalfPlane.qExpansion_smul (ModularFormClass.analyticAt_cuspFunction_zero f one_pos
    (one_mem_strictPeriods_Gamma0 N)) c, PowerSeries.coeff_smul, smul_eq_mul]

theorem form_ne_zero {N : ℕ} (f : CuspForm (Gamma0 N) 2) (h : ModularFormClass.qCoeff f 1 = 1) : f ≠ 0 := by
  intro h0
  subst h0
  have e := qCoeff_smul 0 (0 : CuspForm (Gamma0 N) 2) 1
  rw [zero_smul] at e
  rw [e, zero_mul] at h
  exact zero_ne_one h

/-- **On a line of forms, the Hecke eigenvalue is the curve's trace.** If `dim S₂(Γ₀(p)) = 1` and `E` has conductor `p`, every eigenvalue
of `T_ℓ` there is `ℓ + 1 − #E(𝔽_ℓ)`. -/
theorem hecke_eigenvalue (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} (hp : p.Prime) (hE : PrimeConductor E p)
    (hdim : Module.finrank ℂ (CuspForm (Gamma0 p) 2) = 1) (ℓ : Nat.Primes) (hℓp : ¬ (ℓ : ℕ) ∣ p) (μ : ℂ)
    (hμ : Module.End.HasEigenvalue (CuspForm.heckeTLin 2 ℓ.2 hℓp : Module.End ℂ (CuspForm (Gamma0 p) 2)) μ) :
    μ = ((ℓ : ℕ) : ℂ) + 1 - pts E ℓ := by
  obtain ⟨f, hf1, hfl⟩ := curve_form E hp hE
  have hf0 := form_ne_zero f hf1
  obtain ⟨g, hg⟩ := hμ.exists_hasEigenvector
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' f hf0).1 hdim g
  have hc : c ≠ 0 := fun h => hg.2 (by rw [h, zero_smul])
  have h1 : CuspForm.heckeTLin 2 ℓ.2 hℓp f = μ • f := by
    have e := hg.apply_eq_smul
    rw [map_smul, smul_comm] at e
    exact smul_right_injective _ hc e
  have h2 := qCoeff_heckeT_one f ℓ.2 hℓp
  rw [h1, qCoeff_smul, hf1, mul_one] at h2
  rw [h2, hfl ℓ (fun h => hℓp (h ▸ dvd_refl _))]

/-- **The eigenvalue of the supersingular Hecke step on the curve's speeds is `a_ℓ(E)`**: at a level with one wave, every eigenvalue
of `B(ℓ)` on a vector of sum zero is `ℓ + 1 − #E(𝔽_ℓ)`. -/
theorem curve_eigenvalue (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} (hp : p.Prime) (hE : PrimeConductor E p)
    (hdim : Module.finrank ℂ (CuspForm (Gamma0 p) 2) = 1)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p) [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : ¬ (ℓ : ℕ) ∣ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (v : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℂ) (μ : ℂ) (hv : v ≠ 0) (hsum : ∑ i, v i = 0)
    (hev : ((ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc).map (Int.cast : ℤ → ℂ)) *ᵥ v = μ • v) :
    μ = ((ℓ : ℕ) : ℂ) + 1 - pts E ℓ :=
  hecke_eigenvalue E hp hE hdim ℓ hℓp μ
    (RH.Physics.brandt_hecke_exact_every_level p hp A hA ℓ hℓp hαc hβc v μ hv hsum hev)

/-- **One set of speeds for the curve, at every prime.** At a prime level `p` with one wave and for every elliptic curve `E` over `ℚ` of
conductor `p`: a vector `v ≠ 0` of sum zero on the supersingular points of characteristic `p` with `B(ℓ) v = (ℓ + 1 − #E(𝔽_ℓ)) v`
for every prime `ℓ ≠ p`. -/
theorem curve_speeds (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} (hp : p.Prime) (hE : PrimeConductor E p)
    (hdim : Module.finrank ℂ (CuspForm (Gamma0 p) 2) = 1)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p) [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] :
    haveI : Fact p.Prime := ⟨hp⟩
    ∃ v : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℂ, v ≠ 0 ∧ ∑ x, v x = 0 ∧
      ∀ ℓ : RH.BrandtCommute.Good p,
        ((RH.BrandtCommute.B (IsLocalRing.ResidueField A) p ℓ).map (Int.cast : ℤ → ℂ)) *ᵥ v =
          (((ℓ.1 : ℕ) : ℂ) + 1 - pts E ⟨ℓ.1, ℓ.2.1⟩) • v := by
  haveI : Fact p.Prime := ⟨hp⟩
  have := ValuationSubring.charP_residueField_of_liesOverPrime p A hA
  have := ValuationSubring.isAlgClosed_residueField A
  have hcard : 1 < Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) := by
    have h := RH.RootTriangle.waves_add_one p (IsLocalRing.ResidueField A)
    rw [hdim, Nat.card_eq_fintype_card] at h
    omega
  obtain ⟨v, hv0, hsum, c, hc, -⟩ := RH.BrandtCommute.eigenform_every_level p hp A hA hcard
  refine ⟨v, hv0, hsum, fun ℓ => ?_⟩
  haveI : NeZero ℓ.1 := ⟨ℓ.2.1.ne_zero⟩
  have hℓp : ¬ ((⟨ℓ.1, ℓ.2.1⟩ : Nat.Primes) : ℕ) ∣ p := fun h => ℓ.2.2 ((Nat.prime_dvd_prime_iff_eq ℓ.2.1 hp).1 h)
  have e := curve_eigenvalue E hp hE hdim A hA ⟨ℓ.1, ℓ.2.1⟩ hℓp _ _ v (c ℓ) hv0 hsum (hc ℓ)
  rw [hc ℓ, e]

/-- **Level 11, with no hypothesis on the level**: for every elliptic curve of conductor `11` (the curve `11a`, `y² + y = x³ − x² − 10x − 20`,
and its isogenous curves) the two supersingular points of characteristic `11` carry one vector, an eigenvector of every `B(ℓ)`, `ℓ ≠ 11`,
with eigenvalue `ℓ + 1 − #E(𝔽_ℓ)`. -/
theorem speeds_eleven (E : WeierstrassCurve ℚ) [E.IsElliptic] (hE : PrimeConductor E 11)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 11) [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces 11 1 (IsLocalRing.ResidueField A))] [DecidableEq ↥(ssPlaces 11 1 (IsLocalRing.ResidueField A))] :
    haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    ∃ v : ↥(ssPlaces 11 1 (IsLocalRing.ResidueField A)) → ℂ, v ≠ 0 ∧ ∑ x, v x = 0 ∧
      ∀ ℓ : RH.BrandtCommute.Good 11,
        ((RH.BrandtCommute.B (IsLocalRing.ResidueField A) 11 ℓ).map (Int.cast : ℤ → ℂ)) *ᵥ v =
          (((ℓ.1 : ℕ) : ℂ) + 1 - pts E ⟨ℓ.1, ℓ.2.1⟩) • v :=
  curve_speeds E (by norm_num) hE RH.RootTriangle.first_wave.2 A hA

end RH.CurveFluid

#print axioms RH.CurveFluid.hecke_eigenvalue
#print axioms RH.CurveFluid.curve_eigenvalue
#print axioms RH.CurveFluid.curve_speeds
#print axioms RH.CurveFluid.speeds_eleven
