import Vendor.Whole.Dec31.EdgeModes.EveryLevel
import Vendor.Whole.Dec27.PastExtremal.EntryMult
import Vendor.FLT.Theorems.Thm_ModularCurve_exists_algEquiv_modularFunctionFieldC_swap_and_charLDegeneracyRoof_swap
import Vendor.FLT.Theorems.Thm_ModularCurve_ssPlaces_nonempty
import Vendor.Whole.Dec23.FltInputs.PrincipalRoof
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The Fricke involution `W_ℓ` on the supersingular points of `X₀(ℓ)` mod `p`, and the edge modes at every `(p, ℓ)`

Tom, 2026-12-31: "build the W_ℓ automorphism", "search for stuff".

**Found in the FLT tree, unused until now.** `ModularCurve.exists_algEquiv_modularFunctionFieldC_swap_and_charLDegeneracyRoof_swap`:
for `ℓ ∤ N`, an automorphism `w` of the roof `κ(j, j_ℓ)` (`charLDegeneracyRoof κ N ℓ`, the function field of `X₀(Nℓ)`) with
`w ∘ α = β` and `w ∘ β = α`, the two degeneracy maps exchanged. That is `W_ℓ`.

**Built here.**
* `fricke`: that automorphism at `N = 1`; **`fricke_sq`**: `w² = 1` (the roof is generated over `κ(j)` by `j_ℓ`,
  `RH.PastExtremal.EntryMult.top_le_adjoin`, and `w²` fixes `κ(j)` and `j_ℓ`).
* `frickePlace`: `W_ℓ` on the places of the roof (`Place.congrEquiv`); **`restrict_beta_frickePlace`,
  `restrict_alpha_frickePlace`**: it exchanges the two restrictions, `β(W_ℓ W) = α(W)`, `α(W_ℓ W) = β(W)`;
  `frickePlace_invol`.
* `ssPt`: the places of the roof over two supersingular curves, a finite set (`fiberAlong`, FLT, with the tree's principal
  divisors on the roof); **`ssNet`**: the edge model: source `β`, target `α`, flip `W_ℓ`; **`ssNet_edge`**: every step of the
  supersingular network (every nonzero entry of `ssHeckeMatrixC p κ 1 ℓ`) is carried by one of these places.
* **`fricke_split`** (no hypothesis): for every prime `p` and prime `ℓ ≠ p`, with `P` the supersingular points of `X₀(ℓ)`
  mod `p` (places of the roof over the supersingular curves), `V` the supersingular curves and `f` the points fixed by `W_ℓ`:
  `dim old + 1 = 2V`, `dim old + dim new = P`, and on the new modes `W_ℓ` has `+1` with multiplicity `(P + f)/2 − V` and `−1`
  with multiplicity `(P − f)/2 − V + 1`; the difference is `f − 1`.

**What it teaches.** At every pair of primes the new modes of the supersingular locus of `X₀(ℓ)` are split by `W_ℓ`, and the
only asymmetry between its two signs is its fixed points: the curves whose endomorphism ring contains an element of norm `ℓ`
equal to its own dual up to a unit. At `(167, 2)`: 42 points, 15 curves, 2 fixed, `7 + 6`.

**Not here.** `f` counted by class numbers (Deuring), and the new modes identified with the newforms of level `ℓp`
(forms-to-Brandt).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

namespace RH.EdgeModes

open ModularCurve AlgebraicCurve

section Roof

variable (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (hℓp : ℓ ≠ p)

include hℓp

theorem exists_fricke : ∃ w : ↥(charLDegeneracyRoof κ 1 ℓ) ≃ₐ[κ] ↥(charLDegeneracyRoof κ 1 ℓ),
    (∀ x, w (heckeAlphaC κ 1 ℓ x) = heckeBetaC κ 1 ℓ x) ∧ (∀ x, w (heckeBetaC κ 1 ℓ x) = heckeAlphaC κ 1 ℓ x) :=
  (ModularCurve.exists_algEquiv_modularFunctionFieldC_swap_and_charLDegeneracyRoof_swap κ p 1
    (Nat.Prime.not_dvd_one Fact.out) ℓ hℓp).2.2 (Nat.Prime.not_dvd_one Fact.out)

/-- **`W_ℓ` on the roof `κ(j, j_ℓ)`**: the automorphism exchanging the two degeneracy maps. -/
def fricke : ↥(charLDegeneracyRoof κ 1 ℓ) ≃ₐ[κ] ↥(charLDegeneracyRoof κ 1 ℓ) :=
  Classical.choose (exists_fricke κ p ℓ hℓp)

theorem fricke_alpha (x : modularFunctionFieldC κ 1) :
    fricke κ p ℓ hℓp (heckeAlphaC κ 1 ℓ x) = heckeBetaC κ 1 ℓ x :=
  (Classical.choose_spec (exists_fricke κ p ℓ hℓp)).1 x

theorem fricke_beta (x : modularFunctionFieldC κ 1) :
    fricke κ p ℓ hℓp (heckeBetaC κ 1 ℓ x) = heckeAlphaC κ 1 ℓ x :=
  (Classical.choose_spec (exists_fricke κ p ℓ hℓp)).2 x

/-- **`W_ℓ² = 1`.** -/
theorem fricke_sq (y : ↥(charLDegeneracyRoof κ 1 ℓ)) : fricke κ p ℓ hℓp (fricke κ p ℓ hℓp y) = y := by
  letI := algebraAlong (heckeAlphaC κ 1 ℓ)
  let σ := fricke κ p ℓ hℓp
  let φ₁ : ↥(charLDegeneracyRoof κ 1 ℓ) →ₐ[modularFunctionFieldC κ 1] ↥(charLDegeneracyRoof κ 1 ℓ) :=
    { toRingHom := (σ.toRingEquiv.toRingHom).comp σ.toRingEquiv.toRingHom
      commutes' := fun x => by
        show σ (σ (heckeAlphaC κ 1 ℓ x)) = heckeAlphaC κ 1 ℓ x
        rw [fricke_alpha, fricke_beta] }
  have hS : (⊤ : IntermediateField (modularFunctionFieldC κ 1) ↥(charLDegeneracyRoof κ 1 ℓ)) =
      IntermediateField.adjoin (modularFunctionFieldC κ 1) {heckeBetaC κ 1 ℓ (jGeomGen κ 1)} :=
    le_antisymm RH.PastExtremal.EntryMult.top_le_adjoin le_top
  have hext := IntermediateField.algHom_ext_of_eq_adjoin _ hS
    (φ₁ := φ₁.comp (⊤ : IntermediateField (modularFunctionFieldC κ 1) ↥(charLDegeneracyRoof κ 1 ℓ)).val)
    (φ₂ := (AlgHom.id _ _).comp (⊤ : IntermediateField (modularFunctionFieldC κ 1) ↥(charLDegeneracyRoof κ 1 ℓ)).val)
    (fun x hx => by
      rw [Set.mem_singleton_iff] at hx
      subst hx
      show σ (σ (heckeBetaC κ 1 ℓ (jGeomGen κ 1))) = heckeBetaC κ 1 ℓ (jGeomGen κ 1)
      rw [fricke_beta, fricke_alpha])
  exact congrArg (fun F => F ⟨y, trivial⟩) hext

/-- **`W_ℓ` on the places of `X₀(ℓ)`.** -/
def frickePlace : Place κ ↥(charLDegeneracyRoof κ 1 ℓ) ≃ Place κ ↥(charLDegeneracyRoof κ 1 ℓ) :=
  Place.congrEquiv (fricke κ p ℓ hℓp).toRingEquiv (fun c => (fricke κ p ℓ hℓp).commutes c)

theorem mem_frickePlace (W : Place κ ↥(charLDegeneracyRoof κ 1 ℓ)) (y : ↥(charLDegeneracyRoof κ 1 ℓ)) :
    y ∈ (frickePlace κ p ℓ hℓp W).toValuationSubring ↔ (fricke κ p ℓ hℓp).symm y ∈ W.toValuationSubring :=
  Iff.rfl

theorem fricke_symm_beta (x : modularFunctionFieldC κ 1) :
    (fricke κ p ℓ hℓp).symm (heckeBetaC κ 1 ℓ x) = heckeAlphaC κ 1 ℓ x := by
  rw [AlgEquiv.symm_apply_eq, fricke_alpha]

theorem fricke_symm_alpha (x : modularFunctionFieldC κ 1) :
    (fricke κ p ℓ hℓp).symm (heckeAlphaC κ 1 ℓ x) = heckeBetaC κ 1 ℓ x := by
  rw [AlgEquiv.symm_apply_eq, fricke_beta]

variable (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral)

/-- **`W_ℓ` exchanges the two ends**: `β(W_ℓ W) = α(W)`. -/
theorem restrict_beta_frickePlace (W : Place κ ↥(charLDegeneracyRoof κ 1 ℓ)) :
    (frickePlace κ p ℓ hℓp W).restrictAlong (heckeBetaC κ 1 ℓ) hβ = W.restrictAlong (heckeAlphaC κ 1 ℓ) hα := by
  ext1
  refine SetLike.ext fun x => ?_
  show heckeBetaC κ 1 ℓ x ∈ (frickePlace κ p ℓ hℓp W).toValuationSubring ↔ heckeAlphaC κ 1 ℓ x ∈ W.toValuationSubring
  rw [mem_frickePlace, fricke_symm_beta]

theorem restrict_alpha_frickePlace (W : Place κ ↥(charLDegeneracyRoof κ 1 ℓ)) :
    (frickePlace κ p ℓ hℓp W).restrictAlong (heckeAlphaC κ 1 ℓ) hα = W.restrictAlong (heckeBetaC κ 1 ℓ) hβ := by
  ext1
  refine SetLike.ext fun x => ?_
  show heckeAlphaC κ 1 ℓ x ∈ (frickePlace κ p ℓ hℓp W).toValuationSubring ↔ heckeBetaC κ 1 ℓ x ∈ W.toValuationSubring
  rw [mem_frickePlace, fricke_symm_alpha]

theorem frickePlace_invol (W : Place κ ↥(charLDegeneracyRoof κ 1 ℓ)) :
    frickePlace κ p ℓ hℓp (frickePlace κ p ℓ hℓp W) = W := by
  ext1
  refine SetLike.ext fun x => ?_
  rw [mem_frickePlace, mem_frickePlace]
  have : (fricke κ p ℓ hℓp).symm ((fricke κ p ℓ hℓp).symm x) = x := by
    rw [AlgEquiv.symm_apply_eq, AlgEquiv.symm_apply_eq, fricke_sq]
  rw [this]

/-! ## The supersingular points of `X₀(ℓ)` -/

variable [Fintype ↥(ssPlaces p 1 κ)]

theorem ell_ne_zero : ((ℓ : ℕ) : κ) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff κ p] at h
  exact hℓp ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 h).symm

theorem roofPrincipal : HasPrincipalDivisors κ ↥(charLDegeneracyRoof κ 1 ℓ) :=
  RH.FltInputs.modularCurve_hasPrincipalDivisors_charLDegeneracyRoof κ 1 ℓ (by simp) (ell_ne_zero κ p ℓ hℓp)

open Classical in
/-- The places of the roof over two supersingular curves. -/
def ssPtSet : Finset (Place κ ↥(charLDegeneracyRoof κ 1 ℓ)) :=
  haveI := roofPrincipal κ p ℓ hℓp
  ((Finset.univ : Finset ↥(ssPlaces p 1 κ)).biUnion fun x => Place.fiberAlong (heckeBetaC κ 1 ℓ) hβ x.1).filter
    fun W => W.restrictAlong (heckeAlphaC κ 1 ℓ) hα ∈ ssPlaces p 1 κ

theorem mem_ssPtSet (W : Place κ ↥(charLDegeneracyRoof κ 1 ℓ)) :
    W ∈ ssPtSet κ p ℓ hℓp hα hβ ↔ W.restrictAlong (heckeBetaC κ 1 ℓ) hβ ∈ ssPlaces p 1 κ ∧
      W.restrictAlong (heckeAlphaC κ 1 ℓ) hα ∈ ssPlaces p 1 κ := by
  haveI := roofPrincipal κ p ℓ hℓp
  classical
  simp only [ssPtSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, Place.mem_fiberAlong]
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    exact ⟨hx ▸ x.2, h⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨⟨_, h1⟩, rfl⟩, h2⟩

/-- **The supersingular points of `X₀(ℓ)` mod `p`.** -/
abbrev ssPt : Type := ↥(ssPtSet κ p ℓ hℓp hα hβ)

open Classical in
/-- **The edge model**: source `β`, target `α`, flip `W_ℓ`. -/
def ssNet : EdgeData (ssPt κ p ℓ hℓp hα hβ) ↥(ssPlaces p 1 κ) where
  s e := ⟨e.1.restrictAlong (heckeBetaC κ 1 ℓ) hβ, ((mem_ssPtSet κ p ℓ hℓp hα hβ e.1).1 e.2).1⟩
  t e := ⟨e.1.restrictAlong (heckeAlphaC κ 1 ℓ) hα, ((mem_ssPtSet κ p ℓ hℓp hα hβ e.1).1 e.2).2⟩
  ι e := ⟨frickePlace κ p ℓ hℓp e.1, (mem_ssPtSet κ p ℓ hℓp hα hβ _).2
    ⟨by rw [restrict_beta_frickePlace κ p ℓ hℓp hα hβ]; exact ((mem_ssPtSet κ p ℓ hℓp hα hβ e.1).1 e.2).2,
     by rw [restrict_alpha_frickePlace κ p ℓ hℓp hα hβ]; exact ((mem_ssPtSet κ p ℓ hℓp hα hβ e.1).1 e.2).1⟩⟩
  invol e := Subtype.ext (frickePlace_invol κ p ℓ hℓp e.1)
  flip_s e := Subtype.ext (restrict_beta_frickePlace κ p ℓ hℓp hα hβ e.1)

/-- **Every step of the supersingular network is carried by a point of `X₀(ℓ)`.** -/
theorem ssNet_edge (x y : ↥(ssPlaces p 1 κ)) (h : ssHeckeMatrixC p κ 1 ℓ hα hβ y x ≠ 0) :
    ∃ e, (ssNet κ p ℓ hℓp hα hβ).s e = x ∧ (ssNet κ p ℓ hℓp hα hβ).t e = y := by
  classical
  by_contra hne
  push_neg at hne
  apply h
  simp only [ssHeckeMatrixC, Matrix.of_apply]
  rw [finsum_eq_zero_of_forall_eq_zero]
  intro W
  rw [if_neg]
  rintro ⟨hx, hy⟩
  have hW : W ∈ ssPtSet κ p ℓ hℓp hα hβ := (mem_ssPtSet κ p ℓ hℓp hα hβ W).2 ⟨hx ▸ x.2, hy ▸ y.2⟩
  exact hne ⟨W, hW⟩ (Subtype.ext hx) (Subtype.ext hy)

end Roof

/-! ## Representatives of the moved points -/

theorem exists_reps {Pt : Type} [Fintype Pt] [DecidableEq Pt] (ι : Pt → Pt) (hι : ∀ e, ι (ι e) = e) :
    ∃ H : Finset Pt, (∀ e ∈ H, ι e ∉ H) ∧ (∀ e, ι e ≠ e → e ∈ H ∨ ι e ∈ H) ∧
      2 * H.card + (Finset.univ.filter fun e => ι e = e).card = Fintype.card Pt := by
  classical
  let n : Pt → ℕ := fun e => (Fintype.equivFin Pt e : ℕ)
  have hn : Function.Injective n := fun a b h => (Fintype.equivFin Pt).injective (Fin.ext h)
  let H := Finset.univ.filter fun e => n e < n (ι e)
  let H' := Finset.univ.filter fun e => n (ι e) < n e
  let Fx := Finset.univ.filter fun e => ι e = e
  refine ⟨H, ?_, ?_, ?_⟩
  · intro e he hie
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, hι] at he hie
    omega
  · intro e he
    have : n e ≠ n (ι e) := fun h => he (hn h).symm
    rcases Nat.lt_or_gt_of_ne this with h | h
    · left; simp [H, h]
    · right; simp [H, hι, h]
  · have hcard' : H'.card = H.card := by
      refine Finset.card_bij (fun e _ => ι e) (fun e he => ?_) (fun a _ b _ h => ?_) (fun b hb => ?_)
      · simp only [H, H', Finset.mem_filter, Finset.mem_univ, true_and, hι] at he ⊢; exact he
      · rw [← hι a, h, hι]
      · refine ⟨ι b, ?_, hι b⟩
        simp only [H, H', Finset.mem_filter, Finset.mem_univ, true_and, hι] at hb ⊢; exact hb
    have hpart : Finset.univ = H ∪ H' ∪ Fx := by
      ext e
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, H, H', Fx, true_iff]
      by_cases h : ι e = e
      · right; exact h
      · have : n e ≠ n (ι e) := fun h' => h (hn h').symm
        rcases Nat.lt_or_gt_of_ne this with h1 | h1
        · left; left; exact h1
        · left; right; exact h1
    have hd1 : Disjoint H H' := by
      rw [Finset.disjoint_filter]; intro e _ h1 h2; omega
    have hd2 : Disjoint (H ∪ H') Fx := by
      rw [Finset.disjoint_union_left]
      constructor
      · rw [Finset.disjoint_filter]; intro e _ h1 h2; rw [h2] at h1; omega
      · rw [Finset.disjoint_filter]; intro e _ h1 h2; rw [h2] at h1; omega
    have hP : Fintype.card Pt = H.card + H'.card + Fx.card := by
      rw [← Finset.card_univ, hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    show 2 * H.card + Fx.card = Fintype.card Pt
    omega

/-! ## The split at every `(p, ℓ)` -/

open Classical in
/-- **`W_ℓ` on the edge modes of the supersingular locus of `X₀(ℓ)` mod `p`, at every pair of primes.** With `P` the supersingular
points of `X₀(ℓ)`, `V` the supersingular curves and `f` the points fixed by `W_ℓ`: `dim old + 1 = 2V`, `dim old + dim new = P`,
`2 · dim(new, W_ℓ = +1) + 2V = P + f` and `2 · dim(new, W_ℓ = −1) + 2V + f = P + 2`. -/
theorem fricke_split (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hα : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    haveI : IsAlgClosed (IsLocalRing.ResidueField A) :=
      RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed A
    haveI : CharP (IsLocalRing.ResidueField A) p := ValuationSubring.charP_residueField_of_liesOverPrime_def hp hA
    let D := ssNet (IsLocalRing.ResidueField A) p ℓ hℓp hα hβ
    Module.finrank ℝ D.old + 1 = 2 * Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) ∧
      Module.finrank ℝ D.old + Module.finrank ℝ D.new = Fintype.card (ssPt (IsLocalRing.ResidueField A) p ℓ hℓp hα hβ) ∧
      2 * Module.finrank ℝ ↥(D.new ⊓ D.W 1) + 2 * Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) =
        Fintype.card (ssPt (IsLocalRing.ResidueField A) p ℓ hℓp hα hβ) + (Finset.univ.filter fun e => D.ι e = e).card ∧
      2 * Module.finrank ℝ ↥(D.new ⊓ D.W (-1)) + 2 * Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) +
        (Finset.univ.filter fun e => D.ι e = e).card = Fintype.card (ssPt (IsLocalRing.ResidueField A) p ℓ hℓp hα hβ) + 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  haveI : IsAlgClosed (IsLocalRing.ResidueField A) :=
    RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed A
  haveI : CharP (IsLocalRing.ResidueField A) p := ValuationSubring.charP_residueField_of_liesOverPrime_def hp hA
  haveI : Nonempty ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) :=
    (ModularCurve.ssPlaces_nonempty p 1 hp.not_dvd_one (IsLocalRing.ResidueField A)).to_subtype
  intro D
  obtain ⟨H, hH1, hH2, hHc⟩ := exists_reps D.ι D.invol
  obtain ⟨h1, h2, h3, h4⟩ := split_every_level p hp A hA ℓ hℓp hα hβ D
    (ssNet_edge (IsLocalRing.ResidueField A) p ℓ hℓp hα hβ) H hH1 hH2
  refine ⟨h1, h2, by omega, by omega⟩

end RH.EdgeModes
