import Vendor.Whole.Nov07.EichlerFromRamanujan
import Vendor.Whole.Nov07.WeilDeligne.RamanujanFromPointCount
import Vendor.Whole.Nov07.WeilDeligne.ESWeilFromWeilKummer
import Vendor.Whole.Nov07.FrSurjectiveFromFLT

/-!
# The two Weil–Eichler doors that take the Weil conjectures as a hypothesis

`eichlerCorrespondence_of_weil_pointCount` and `eichlerCorrespondence_of_tate_lefschetz`, moved unchanged from
`WireWeil.lean` (2026-12-28), which imports this file. They do not need the P2M proof of Weil for curves that
`WireWeil.lean` imports for `eichlerCorrespondence_of_zeta_numerator`, and that import declares a name the AxiomWeil port
declares too; here they can be discharged next to the port (`Vendor/Whole/Dec28/WeilDischarge`).
-/

namespace RH.EsTower.Wire

open Matrix RH.EsTower AlgebraicGeometry CategoryTheory AlgebraicCurve ModularCurve

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `EichlerCorrespondence m B primes` holds if the Weil conjectures hold (`WeilConjecturesStatement`) and, for every
`ℓ ∈ primes`, there are a finite field `F` with `ℓ` elements, a smooth proper geometrically irreducible curve `X` over
`Spec F`, and complex numbers `α j, β j` such that for every `n ≥ 1` some extension `E` of `F` of degree `n` has
`#X(E) = 1 + ℓⁿ − ∑_j (α jⁿ + β jⁿ)`, and every eigenvalue `λ` of `B ℓ` on a nonzero real vector `v` with `m ⬝ᵥ v = 0`
equals `α j + β j` for some `j`. Proof path: `pencil_hodge_of_eichler` (`EichlerCorrespondence` gives the Hodge
hypothesis of the pencil form `pencilForm m (2√ℓ) (B ℓ)` at every Hecke prime) — Deligne's power-sum lemma against the
Frobenius eigenvalues of `H¹` bounds `|α j + β j|` by `2√ℓ`. -/
theorem eichlerCorrespondence_of_weil_pointCount (hW : RHIntake.PointCount.WeilConjecturesStatement)
    {m : ι → ℝ} {B : ℕ → Matrix ι ι ℝ} {primes : Set ℕ}
    (hPC : ∀ ℓ ∈ primes, ∃ (F : Type) (_ : Finite F) (_ : Field F) (_ : Nat.card F = ℓ)
      (X : Over (Spec (.of F))) (_ : GeometricallyIrreducible X.hom) (_ : IsProper X.hom)
      (_ : SmoothOfRelativeDimension 1 X.hom) (κ : Type) (_ : Fintype κ) (α β : κ → ℂ),
      (∀ n : ℕ, 0 < n → ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E),
        Module.finrank F E = n ∧
        (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) : ℂ) =
          1 + (ℓ : ℂ) ^ n - ∑ j, (α j ^ n + β j ^ n)) ∧
      ∀ (v : ι → ℝ) (lam : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B ℓ *ᵥ v = lam • v → ∃ j, (lam : ℂ) = α j + β j) :
    EichlerCorrespondence m B primes := by
  refine RHIntake.EichlerRam.eichlerCorrespondence_of_ramanujan fun ℓ hℓ v lam hv hperp hev => ?_
  obtain ⟨F, _, _, hF, X, _, _, _, κ, _, α, β, hLef, hcover⟩ := hPC ℓ hℓ
  obtain ⟨j, hj⟩ := hcover v lam hv hperp hev
  have h := (RHIntake.PointCount.test_ramanujan_of_pointCount hW F hF X α β hLef j).2.2
  rw [← hj] at h
  simpa [Complex.norm_real, Real.norm_eq_abs] using h

/-- `EichlerCorrespondence m B primes` holds if the Weil conjectures hold (`WeilConjecturesStatement`) and, for every
`ℓ ∈ primes`, there are FLT's modular curve data in characteristic `ℓ` (`K`, `N`, `data`, `hKr` as in
`eichlerCorrespondence_of_tate_embedding`), a finite-dimensional complex space `V`, a ring map `ρ : End(Pic⁰) → End_ℂ V`,
a `ℂ`-linear `φ : ℂ^ι → V`, a finite field `F` with `ℓ` elements and a smooth proper geometrically irreducible curve `X`
over `Spec F`, such that for every `n ≥ 1` some extension `E` of `F` of degree `n` has `#X(E) = 1 + ℓⁿ − ∑ λⁿ` over the
roots `λ` of the characteristic polynomial of `ρ Fr`, those roots are stable under `λ ↦ ℓ/λ`, `φ` is injective on real
vectors `v` with `m ⬝ᵥ v = 0`, and `φ (B ℓ w) = ρ T (φ w)` for every `w`. Proof path: `pencil_hodge_of_eichler`
(`EichlerCorrespondence` gives the Hodge hypothesis of the pencil form `pencilForm m (2√ℓ) (B ℓ)` at every Hecke
prime) — Deligne's power-sum lemma and the pairing give `‖λ‖ = √ℓ` for the eigenvalues of `ρ Fr`, FLT's
Eichler–Shimura relations bound the eigenvalues of `ρ T = ρ Fr + ρ Ver` by `2√ℓ`, and `φ` carries each photon-free
Brandt eigenvalue to one of them. -/
theorem eichlerCorrespondence_of_tate_lefschetz (hW : RHIntake.PointCount.WeilConjecturesStatement)
    {m : ι → ℝ} {B : ℕ → Matrix ι ι ℝ} {primes : Set ℕ}
    (h : ∀ ℓ ∈ primes,
      ∃ (K : Type) (_ : Field K) (N : ℕ) (_ : NeZero N) (_ : IsAlgClosed K)
        (_ : IsCurveOver K (modularFunctionFieldC K N)) (_ : Fact ℓ.Prime) (_ : CharP K ℓ)
        (data : ModularPolynomialData ℓ) (hKr : KroneckerCongruence ℓ data)
        (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
        (ρ : AddMonoid.End (Pic0 K (modularFunctionFieldC K N)) →+* Module.End ℂ V)
        (φ : (ι → ℂ) →ₗ[ℂ] V) (F : Type) (_ : Finite F) (_ : Field F) (_ : Nat.card F = ℓ)
        (X : Over (Spec (.of F))) (_ : GeometricallyIrreducible X.hom) (_ : IsProper X.hom)
        (_ : SmoothOfRelativeDimension 1 X.hom),
        (∀ n : ℕ, 0 < n → ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E),
          Module.finrank F E = n ∧
          (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) : ℂ) =
            1 + (ℓ : ℂ) ^ n -
              (((LinearMap.charpoly (ρ (RHIntake.FLTLink.FrE K N data hKr))).roots).map (· ^ n)).sum) ∧
        ((LinearMap.charpoly (ρ (RHIntake.FLTLink.FrE K N data hKr))).roots).map (fun z => (ℓ : ℂ) / z) =
          (LinearMap.charpoly (ρ (RHIntake.FLTLink.FrE K N data hKr))).roots ∧
        (∀ v : ι → ℝ, m ⬝ᵥ v = 0 → φ (fun i => (v i : ℂ)) = 0 → v = 0) ∧
        (∀ w : ι → ℂ, φ ((B ℓ).map (Complex.ofRealHom) *ᵥ w) = ρ (RHIntake.FLTLink.TE K N data hKr) (φ w))) :
    EichlerCorrespondence m B primes := by
  refine RHIntake.EichlerRam.eichlerCorrespondence_of_ramanujan fun ℓ hℓ v lam hv hperp hev => ?_
  obtain ⟨K, _, N, _, _, _, hp, _, data, hKr, V, _, _, _, ρ, φ, F, _, _, hF, X, _, _, _, hLef, hdual, hinj, hint⟩ :=
    h ℓ hℓ
  have hsurj := RHIntake.FrSurj.frE_surjective K N data hKr
  have hFV : ρ (RHIntake.FLTLink.FrE K N data hKr) * ρ (RHIntake.FLTLink.VerE K N data hKr) =
      (ℓ : Module.End ℂ V) := by
    rw [← map_mul, RHIntake.FLTLink.fr_mul_ver K N data hKr hsurj]; exact map_natCast ρ ℓ
  have hVF : ρ (RHIntake.FLTLink.VerE K N data hKr) * ρ (RHIntake.FLTLink.FrE K N data hKr) =
      (ℓ : Module.End ℂ V) := by
    rw [← map_mul, RHIntake.FLTLink.ver_mul_fr K N data hKr]; exact map_natCast ρ ℓ
  have hR := RHIntake.WeilKummer.test_ramanujan_of_weil_kummer hW hp.out.pos F hF X V
    (ρ (RHIntake.FLTLink.FrE K N data hKr)) (ρ (RHIntake.FLTLink.VerE K N data hKr)) hFV hVF hLef hdual
  set w : ι → ℂ := fun i => (v i : ℂ) with hw
  have hBw : (B ℓ).map Complex.ofRealHom *ᵥ w = (lam : ℂ) • w := by
    funext i
    have := congrFun hev i
    have h2 := RingHom.map_mulVec Complex.ofRealHom (B ℓ) v i
    rw [this] at h2
    change ((B ℓ).map Complex.ofRealHom *ᵥ (Complex.ofRealHom ∘ v)) i = _
    rw [← h2]
    simp [hw]
  have hφ0 : φ w ≠ 0 := fun h0 => hv (hinj v hperp h0)
  have hT : Module.End.HasEigenvalue
      (ρ (RHIntake.FLTLink.FrE K N data hKr) + ρ (RHIntake.FLTLink.VerE K N data hKr)) (lam : ℂ) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := φ w)
    refine ⟨?_, hφ0⟩
    rw [Module.End.mem_eigenspace_iff, ← map_add, ← RHIntake.FLTLink.T_eq_add K N data hKr, ← hint, hBw, map_smul]
  have := (hR _ hT).2
  simpa using this

end

end RH.EsTower.Wire
