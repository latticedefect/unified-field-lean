import Lib.GaloisRep.Main.SphericalAllRanks
import Lib.GaloisRep.Main.AvatarCompatibility
import Lib.GaloisRep.Main.AttachedDeterminant
import Vendor.Dec12.GluedGenus

/-!
# The bridge: grh-compact's Galois representations in the record's terms

grh-compact proves that every eigenform on the standard definite unitary space over its CM fields has an attached
continuous `ℓ`-adic Galois representation (`sphericalCompat_std`, Chenevier–Harris). This file reads that theorem
in the record's terms (`RH.GluedGenus.IsFrobeniusAt`, traces in `PadicAlgCl ℓ`).

* **The groups** (`omegaEquiv`, `toAbs`, `toAbs_injective`): grh-compact's `Ω` is `AlgebraicClosure ℚ`, and
  `Gal(Ω/E)` embeds in the record's `Field.absoluteGaloisGroup ℚ`.
* **The Frobenius elements** (`isFrobeniusAt_of_isFrob`): a grh-compact arithmetic Frobenius at a place `A` of `Ω`
  over `p` is a Frobenius element at `p` in the record's sense. The record's prime of `ℤ̄` is the centre of `A`.
* **Rank two** (`trace_eq_of_kill`): if `X² − tX + d` kills `M` and `det M = d ≠ 0`, then `tr M = t`.
* **The bridge** (`exists_attached_killed`, `bridge_rank_two`):
  - grh-compact's attached representation is killed by the Hecke polynomial at every good split place;
  - in rank two, at a place of prime norm `p` with Hecke polynomial `X² − tX + d`, its geometric Frobenius `s` has
    `s⁻¹` a record Frobenius element at `p`, and `tr r(s) = t` once `det r(s) = d` (`bridge_rank_two`).

* **The determinant** (`det_at_frob`):
  - grh-compact's `Attached.exists_det_eq_avatar` gives `det r = avatar θ` for an algebraic Hecke character `θ` with
    `θ(x) = (−1)ⁿ Q(0)` at every uniformiser `x` of a split place;
  - its `avatarCompatAt_of_stablyUnram` gives the avatar at a geometric Frobenius as `ι θ(x)` for some uniformiser;
  - together, `det r(s) = ι((−1)ⁿ Q(0))`.
* **Rank two without hypothesis** (`bridge_rank_two'`): at every good split place of prime norm `p` with Hecke
  polynomial `X² − tX + d`, `s⁻¹` is a record Frobenius element at `p` and `tr r(s) = t`.

grh-compact states its local-global compatibility as polynomials killing Frobenius, not as equal characteristic
polynomials. In rank two the determinant closes the gap. Still to do: identify the image of `toAbs` with the record's
subgroups (`galE D`), and give ranks above two (a killing polynomial and the determinant fix the eigenvalues, not
always their multiplicities).
-/

set_option autoImplicit false

noncomputable section

namespace RH.UnitaryBridge

open RH.GluedGenus Polynomial NumberField

/-! ## 1. `Gal(Ω/E)` inside the absolute Galois group of `ℚ` -/

/-- grh-compact's `Ω` is `AlgebraicClosure ℚ`: the identity, as a ring isomorphism. -/
def omegaEquiv : Ω ≃+* AlgebraicClosure ℚ where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

section Group

variable {E : Type} [Field E] [Algebra E Ω]

/-- An `E`-automorphism of `Ω = ℚ̄` is a `ℚ`-automorphism: forget `E`-linearity. -/
def toAbs : Gal(Ω/E) →* Field.absoluteGaloisGroup ℚ where
  toFun σ := AlgEquiv.ofRingEquiv (f := (omegaEquiv.symm.trans σ.toRingEquiv).trans omegaEquiv)
    fun q => by simp only [eq_ratCast, map_ratCast]
  map_one' := AlgEquiv.ext fun _ => rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => rfl

theorem toAbs_apply (σ : Gal(Ω/E)) (x : AlgebraicClosure ℚ) :
    (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from toAbs σ) x = omegaEquiv (σ (omegaEquiv.symm x)) := rfl

theorem toAbs_injective : Function.Injective (toAbs (E := E)) := fun σ τ h =>
  AlgEquiv.ext fun x => by
    have := congrArg (fun g : Field.absoluteGaloisGroup ℚ =>
      (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from g) (omegaEquiv x)) h
    simpa [toAbs_apply] using this

end Group

/-! ## 2. grh-compact's Frobenius is the record's Frobenius -/

section Frob

variable {E : Type} [Field E] [Algebra E Ω]

/-- Algebraic integers lie in every place of `Ω`. -/
theorem mem_of_isIntegral (A : ValuationSubring Ω) {x : Ω} (hx : IsIntegral ℤ x) : A.valuation x ≤ 1 :=
  (Valuation.valuationSubring.integers A.valuation).mem_of_integral hx.tower_top

/-- **A grh-compact Frobenius at a place over `p` is a record Frobenius at `p`.** -/
theorem isFrobeniusAt_of_isFrob {σ : Gal(Ω/E)} {A : ValuationSubring Ω} {p : ℕ} (hp : p.Prime)
    (hA : A.valuation (p : Ω) < 1) (hF : IsFrob A p σ) : IsFrobeniusAt (toAbs σ) p := by
  rw [isFrobeniusAt_iff_vendored hp]
  have hint : ∀ z : Zbar, A.valuation (omegaEquiv.symm (z : AlgebraicClosure ℚ)) ≤ 1 := fun z =>
    mem_of_isIntegral A (by
      have : IsIntegral ℤ (z : AlgebraicClosure ℚ) := z.2
      exact this.map (omegaEquiv.symm.toRingHom.toIntAlgHom))
  let ι : Zbar →+* A :=
    { toFun := fun z => ⟨omegaEquiv.symm (z : AlgebraicClosure ℚ), (A.valuation_le_one_iff _).1 (hint z)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ => Subtype.ext (by simp) }
  let Q : Ideal Zbar := (IsLocalRing.maximalIdeal A).comap ι
  have hQ : ∀ z : Zbar, z ∈ Q ↔ A.valuation (omegaEquiv.symm (z : AlgebraicClosure ℚ)) < 1 := fun z => by
    show ι z ∈ IsLocalRing.maximalIdeal A ↔ _
    rw [ValuationSubring.valuation_lt_one_iff]
    rfl
  refine ⟨Q, Ideal.comap_isPrime _ _, ?_, fun x => ?_⟩
  · have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
    refine (hmax.eq_of_le ?_ ?_).symm
    · intro htop
      have h1 : (1 : ℤ) ∈ Q.under ℤ := htop ▸ Submodule.mem_top
      rw [Ideal.under, Ideal.mem_comap, hQ] at h1
      simp at h1
    · rw [Ideal.span_le]
      rintro _ rfl
      show algebraMap ℤ Zbar p ∈ Q
      rw [hQ]
      simpa using hA
  · rw [hQ]
    have hx := hF.2 (omegaEquiv.symm (x : AlgebraicClosure ℚ)) (hint x)
    have he : ((restrictToZbar (toAbs σ) x : Zbar) : AlgebraicClosure ℚ) =
        omegaEquiv (σ (omegaEquiv.symm (x : AlgebraicClosure ℚ))) :=
      algebraMap_restrictToZbar_vendored (toAbs σ) x
    simpa [he, AlgEquiv.smul_def] using hx

end Frob

/-! ## 3. Rank two: a killing polynomial and the determinant give the trace -/

/-- If `M² − tM + d = 0` and `det M = d ≠ 0`, then `tr M = t` (Cayley–Hamilton), for any decidable-equality instance. -/
theorem trace_eq_of_kill {K : Type*} [Field K] [DecidableEq (Fin 2)] (M : Matrix (Fin 2) (Fin 2) K) {t d : K}
    (hd : d ≠ 0) (hdet : M.det = d) (hk : M * M - t • M + d • (1 : Matrix (Fin 2) (Fin 2) K) = 0) :
    M.trace = t := by
  have hdet2 : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    convert Matrix.det_fin_two M
  have hCH : M * M - M.trace • M + d • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
    rw [← hdet, hdet2, Matrix.trace_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hdiff : (t - M.trace) • M = 0 := by
    have e : (t - M.trace) • M = (M * M - M.trace • M + d • (1 : Matrix (Fin 2) (Fin 2) K)) -
        (M * M - t • M + d • (1 : Matrix (Fin 2) (Fin 2) K)) := by
      rw [sub_smul]
      abel
    rw [e, hCH, hk, sub_zero]
  rcases smul_eq_zero.1 hdiff with h | h
  · exact (sub_eq_zero.1 h).symm
  · exact absurd (by rw [← hdet, h, Matrix.det_zero]) hd

/-! ## 4. grh-compact's theorem, read at the places -/

section Bridge

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [CMType E] [WeilData E]
  {n : Type} [Fintype n] [Nonempty n]

/-- **The attached representation is killed by the Hecke polynomial at every good split place** (grh-compact's
`sphericalCompat_std`): one continuous `r : Gal(Ω/E) → GL_n(ℚ̄_ℓ)` attached to the eigenform `f`, and at every split
place `w` where `f` has Hecke polynomial `Q`, every place `A` of `Ω` over `w` not above `ℓ`, and every geometric
Frobenius `s` at `A`, `Q(r(s)) = 0`. -/
theorem exists_attached_killed {P κ f} (hf : f ∈ (stdSpace E n).forms κ) (he : IsEigenform f P) (w₀ : FinPlace E) :
    ∃ r : GalRep ℓ E n, Attached P r ∧ ∀ w hw Q (A : ClosurePlace), HasHeckePolyAt f w hw Q → IsPlaceOver A w →
      A.valuation ℓ = 1 → ∀ s, IsFrob A w.q s⁻¹ → aeval (r s).1 (Q.map ιℓ.toRingHom) = 0 := by
  obtain ⟨⟨r, hr⟩, -⟩ := sphericalCompat_std (ℓ := ℓ) (E := E) (n := n) w₀ hf he
  refine ⟨r, hr, fun w hw Q A hQ hA hℓ s hs => ?_⟩
  obtain ⟨-, -, hkill⟩ := (sphericalCompat_std (ℓ := ℓ) (E := E) (n := n) w hf he).2 hr hQ.1 A hA
  exact (hkill hw Q hQ s hs).1 hℓ

/-- **The bridge in rank two.** For an eigenform `f` on the standard definite unitary space of rank 2, grh-compact's
attached representation `r` is continuous, and at every good split place `w` of prime norm `p` where `f` has Hecke
polynomial `X² − tX + d` (`d ≠ 0`), every place `A` over `w` not above `ℓ` and every geometric Frobenius `s` at `A`
with `det r(s) = d`: `s⁻¹` is a Frobenius element at `p` in the record's sense (in `Gal(ℚ̄/ℚ)`, through `toAbs`), and
`tr r(s) = t`. -/
theorem bridge_rank_two {P κ f} (hf : f ∈ (stdSpace E (Fin 2)).forms κ) (he : IsEigenform f P) (w₀ : FinPlace E) :
    ∃ r : GalRep ℓ E (Fin 2), Continuous (fun γ => ((r γ).1 : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) ∧
      ∀ w hw (t d : ℂ) (A : ClosurePlace) s, HasHeckePolyAt f w hw (X ^ 2 - C t * X + C d) → d ≠ 0 →
        w.q.Prime → IsPlaceOver A w → A.valuation ℓ = 1 → IsFrob A w.q s⁻¹ →
        (r s).1.det = ιℓ d → IsFrobeniusAt (toAbs s⁻¹) w.q ∧ (r s).1.trace = ιℓ t := by
  obtain ⟨r, hr, hkill⟩ := exists_attached_killed (ℓ := ℓ) (n := Fin 2) hf he w₀
  refine ⟨r, Units.continuous_val.comp hr.1, fun w hw t d A s hQ hd hq hA hℓ hs hdet => ⟨?_, ?_⟩⟩
  · refine isFrobeniusAt_of_isFrob hq ?_ hs
    have hmem : ((w.q : ℕ) : 𝓞 E) ∈ w.asIdeal := Ideal.absNorm_mem w.asIdeal
    have := (hA ((w.q : ℕ) : 𝓞 E)).2 hmem
    simpa using this
  · have hk := hkill w hw _ A hQ hA hℓ s hs
    have hmap : (X ^ 2 - C t * X + C d : ℂ[X]).map ιℓ.toRingHom =
        X ^ 2 - C (ιℓ t) * X + C (ιℓ d) := by
      simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul]
    rw [hmap] at hk
    have hd' : ιℓ d ≠ 0 := by simpa using hd
    have hk' : (r s).1 * (r s).1 - ιℓ t • (r s).1 + ιℓ d • (1 : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = 0 := by
      simpa [pow_two, Algebra.smul_def, Matrix.algebraMap_eq_diagonal] using hk
    exact trace_eq_of_kill (r s).1 hd' hdet hk'

omit [Nonempty n] in
/-- **The determinant at a Frobenius element** (grh-compact's `Attached.exists_det_eq_avatar` with
`avatarCompatAt_of_stablyUnram`): at every split place `w` where `f` has Hecke polynomial `Q`, every place `A` over `w`
not above `ℓ` and every geometric Frobenius `s` at `A`, `det r(s) = ι((−1)ⁿ Q(0))`. -/
theorem det_at_frob {P κ f} (hf : f ∈ (stdSpace E n).forms κ) (he : IsEigenform f P) {r : GalRep ℓ E n}
    (hr : Attached P r) : ∀ w hw Q (A : ClosurePlace), HasHeckePolyAt f w hw Q → IsPlaceOver A w →
      A.valuation ℓ = 1 → ∀ s, IsFrob A w.q s⁻¹ →
      (r s).1.det = ιℓ ((-1) ^ Fintype.card n * Q.coeff 0) := by
  obtain ⟨θ, -, hloc, hdet⟩ := hr.exists_det_eq_avatar hf he
  intro w hw Q A hQ hA hℓ s hs
  rw [hdet s]
  obtain ⟨-, -, hk⟩ := avatarCompatAt_of_stablyUnram (ℓ := ℓ) (w := w) θ hA
  obtain ⟨x, hx, -, hkill⟩ := hk s 1 le_rfl (by simpa using hs)
  have hval := (hloc w hw x).2 (by simpa using hx) hQ
  have h1 := hkill.1 hℓ
  have hentry := congrArg (fun M : Matrix (Fin 1) (Fin 1) (PadicAlgCl ℓ) => M 0 0) h1
  simp only [map_sub, aeval_X, aeval_C] at hentry
  rw [← hval]
  simpa [sub_eq_zero, Matrix.algebraMap_matrix_apply] using hentry

/-- **The bridge in rank two, with the determinant**: grh-compact's attached representation is continuous, and at
every good split place `w` of prime norm `p` where `f` has Hecke polynomial `X² − tX + d` (`d ≠ 0`), every place `A`
over `w` not above `ℓ` and every geometric Frobenius `s` at `A`: `s⁻¹` is a Frobenius element at `p` in the record's
sense and `tr r(s) = t`. -/
theorem bridge_rank_two' {P κ f} (hf : f ∈ (stdSpace E (Fin 2)).forms κ) (he : IsEigenform f P) (w₀ : FinPlace E) :
    ∃ r : GalRep ℓ E (Fin 2), Continuous (fun γ => ((r γ).1 : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) ∧
      ∀ w hw (t d : ℂ) (A : ClosurePlace) s, HasHeckePolyAt f w hw (X ^ 2 - C t * X + C d) → d ≠ 0 →
        w.q.Prime → IsPlaceOver A w → A.valuation ℓ = 1 → IsFrob A w.q s⁻¹ →
        IsFrobeniusAt (toAbs s⁻¹) w.q ∧ (r s).1.trace = ιℓ t := by
  obtain ⟨r, hr, hkill⟩ := exists_attached_killed (ℓ := ℓ) (n := Fin 2) hf he w₀
  refine ⟨r, Units.continuous_val.comp hr.1, fun w hw t d A s hQ hd hq hA hℓ hs => ⟨?_, ?_⟩⟩
  · refine isFrobeniusAt_of_isFrob hq ?_ hs
    have hmem : ((w.q : ℕ) : 𝓞 E) ∈ w.asIdeal := Ideal.absNorm_mem w.asIdeal
    have := (hA ((w.q : ℕ) : 𝓞 E)).2 hmem
    simpa using this
  · have hk := hkill w hw _ A hQ hA hℓ s hs
    have hdet := det_at_frob hf he hr w hw _ A hQ hA hℓ s hs
    have hc0 : (X ^ 2 - C t * X + C d : ℂ[X]).coeff 0 = d := by simp
    rw [hc0] at hdet
    simp only [Fintype.card_fin, even_two, Even.neg_pow, one_pow, one_mul] at hdet
    have hmap : (X ^ 2 - C t * X + C d : ℂ[X]).map ιℓ.toRingHom =
        X ^ 2 - C (ιℓ t) * X + C (ιℓ d) := by
      simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul]
    rw [hmap] at hk
    have hd' : ιℓ d ≠ 0 := by simpa using hd
    have hk' : (r s).1 * (r s).1 - ιℓ t • (r s).1 + ιℓ d • (1 : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = 0 := by
      simpa [pow_two, Algebra.smul_def, Matrix.algebraMap_eq_diagonal] using hk
    exact trace_eq_of_kill (r s).1 hd' hdet hk'

end Bridge

end RH.UnitaryBridge
