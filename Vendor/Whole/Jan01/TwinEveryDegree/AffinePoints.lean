import Mathlib

/-!
# (I) and (II), the bridge: the `K`-points of an explicit affine variety over `k` are the solutions in `K`

Tom, 2027-01-01: "do (I) and (II)", "okay last ditch effort to solve".

The AxiomWeil port counts points as `fieldValuedPoints f K = {g : Spec K ⟶ X // g ≫ f = Spec.map (algebraMap k K)}`
(`Stacks.EtaleCohomology.fieldValuedPoints`, `AlgebraicGeometry.pointCount`), and its trace formulas (Tags 03V2, 03VH) speak of
those. Lemma 3 and Prop. 1 speak of sums over polynomials. This file joins the two for affine varieties, in Mathlib alone.

* **`specPointsEquiv`**: the `K`-points of `Spec A` over `Spec k` are the `k`-algebra maps `A → K`.
* **`mvPointsEquiv`**, **`awayPointsEquiv`**, **`quotPointsEquiv`**: out of `k[σ]`, `k[σ][1/g]`, `A/I`.
* **`arrangementPointsEquiv`**: the points of `U_g = Spec k[σ][1/g]` are the `c ∈ Kᵠ` with `g(c) ≠ 0`; `card_arrangementPoints`.
* **`coverPointsEquiv`**: the points of the double cover `V_{g,f} = Spec k[σ, y][1/g]/(y² − f)` are the `(c, y)` with `g(c) ≠ 0`, `y² = f(c)`.
* **`sum_quadraticChar_eq_card_sub_card`**: `Σ_{c ∈ Kᵠ, g(c) ≠ 0} χ_K(f(c)) = #V_{g,f}(K) − #U_g(K)` for `K` finite of odd
  characteristic.

With `RH.TwinEveryDegree.Arrangement.shortSum_eq_arrangement` (`g` the product of the norms at the punctures, `f` at `S`), Lemma 3's
short sum is `#V(𝔽_q) − #U(𝔽_q)` for two explicit affine varieties of dimension `t`, and the trace formula applies to each.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace RH.TwinEveryDegree.AffinePoints

variable {k : Type u} [Field k]

/-- **The `K`-points of `Spec A` over `Spec k` are the `k`-algebra maps `A → K`.** The subtype is the port's
`fieldValuedPoints (Spec.map (algebraMap k A)) K`, word for word. -/
def specPointsEquiv (A : Type u) [CommRing A] [Algebra k A] (K : Type u) [Field K] [Algebra k K] :
    {g : Spec (.of K) ⟶ Spec (.of A) // g ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) =
      Spec.map (CommRingCat.ofHom (algebraMap k K))} ≃ (A →ₐ[k] K) where
  toFun g :=
    { toRingHom := (Spec.preimage g.1).hom
      commutes' := fun r => by
        have h := g.2
        rw [← Spec.map_preimage g.1, ← Spec.map_comp] at h
        have h3 := congrArg (fun φ => φ.hom r) (Spec.map_injective h)
        simpa using h3 }
  invFun φ := ⟨Spec.map (CommRingCat.ofHom φ.toRingHom), by
      rw [← Spec.map_comp]
      congr 1
      ext r
      simp⟩
  left_inv g := by
    apply Subtype.ext
    simp only
    conv_rhs => rw [← Spec.map_preimage g.1]
    rfl
  right_inv φ := by
    ext a
    simp [Spec.preimage_map]

/-- `k`-algebra maps out of `k[σ]` are the points of `Kᵠ`. -/
def mvPointsEquiv (σ : Type u) (K : Type u) [Field K] [Algebra k K] : (MvPolynomial σ k →ₐ[k] K) ≃ (σ → K) where
  toFun φ := φ ∘ MvPolynomial.X
  invFun c := MvPolynomial.aeval c
  left_inv φ := (MvPolynomial.aeval_unique φ).symm
  right_inv c := funext fun i => MvPolynomial.aeval_X c i

/-- `k`-algebra maps out of `k[σ][1/g]` are the points of `Kᵠ` off `g = 0`. -/
def awayPointsEquiv (σ : Type u) (g : MvPolynomial σ k) (K : Type u) [Field K] [Algebra k K] :
    (Localization.Away g →ₐ[k] K) ≃ {c : σ → K // MvPolynomial.aeval c g ≠ 0} where
  toFun ψ := ⟨ψ ∘ algebraMap (MvPolynomial σ k) (Localization.Away g) ∘ MvPolynomial.X, by
      have e := congrArg (fun φ => φ g)
        (MvPolynomial.aeval_unique (ψ.comp (IsScalarTower.toAlgHom k (MvPolynomial σ k) (Localization.Away g))))
      have e' : MvPolynomial.aeval (ψ ∘ algebraMap (MvPolynomial σ k) (Localization.Away g) ∘ MvPolynomial.X) g =
          ψ (algebraMap (MvPolynomial σ k) (Localization.Away g) g) := e.symm
      rw [e']
      exact ((IsLocalization.Away.algebraMap_isUnit g).map ψ).ne_zero⟩
  invFun c := IsLocalization.liftAlgHom (M := Submonoid.powers g) (f := MvPolynomial.aeval c.1) (by
      rintro ⟨y, n, rfl⟩
      simp only [map_pow]
      exact (Ne.isUnit c.2).pow n)
  left_inv ψ := by
    apply IsLocalization.algHom_ext (Submonoid.powers g)
    apply MvPolynomial.algHom_ext
    intro i
    show IsLocalization.lift _ (algebraMap _ _ (MvPolynomial.X i)) = _
    rw [IsLocalization.lift_eq]
    simp <;> rfl
  right_inv c := by
    apply Subtype.ext
    funext i
    show IsLocalization.lift _ (algebraMap _ _ (MvPolynomial.X i)) = _
    rw [IsLocalization.lift_eq]
    simp

/-- `k`-algebra maps out of `A/I` are those out of `A` that kill `I`. -/
def quotPointsEquiv (A : Type u) [CommRing A] [Algebra k A] (I : Ideal A) (K : Type u) [Field K] [Algebra k K] :
    (A ⧸ I →ₐ[k] K) ≃ {ψ : A →ₐ[k] K // ∀ a ∈ I, ψ a = 0} where
  toFun φ := ⟨φ.comp (Ideal.Quotient.mkₐ k I), fun a ha => by simp [Ideal.Quotient.eq_zero_iff_mem.2 ha]⟩
  invFun ψ := Ideal.Quotient.liftₐ I ψ.1 ψ.2
  left_inv φ := by
    apply Ideal.Quotient.algHom_ext
    ext a; rfl
  right_inv ψ := by ext a; rfl

/-! ## The arrangement complement and its double cover -/

/-- The ring of `U_g = 𝔸ᵠ − {g = 0}`. -/
abbrev arrRing (σ : Type u) (g : MvPolynomial σ k) : Type u := Localization.Away g

/-- **The points of `U_g` are the `c` with `g(c) ≠ 0`.** -/
def arrangementPointsEquiv (σ : Type u) (g : MvPolynomial σ k) (K : Type u) [Field K] [Algebra k K] :
    {x : Spec (.of K) ⟶ Spec (.of (arrRing σ g)) // x ≫ Spec.map (CommRingCat.ofHom (algebraMap k (arrRing σ g))) =
      Spec.map (CommRingCat.ofHom (algebraMap k K))} ≃ {c : σ → K // MvPolynomial.aeval c g ≠ 0} :=
  (specPointsEquiv (arrRing σ g) K).trans (awayPointsEquiv σ g K)

/-- The ring of the double cover `V_{g,f} = {(c, y) : g(c) ≠ 0, y² = f(c)}`, in the variables `Option σ` (`none` is `y`). -/
abbrev coverRing (σ : Type u) (g f : MvPolynomial σ k) : Type u :=
  Localization.Away (MvPolynomial.rename (some : σ → Option σ) g) ⧸
    Ideal.span {algebraMap (MvPolynomial (Option σ) k) (Localization.Away (MvPolynomial.rename (some : σ → Option σ) g))
      (MvPolynomial.X none ^ 2 - MvPolynomial.rename some f)}

/-- `ψ` kills the ideal of the cover exactly when it kills its generator. -/
theorem kills_span_iff (σ : Type u) (g f : MvPolynomial σ k) (K : Type u) [Field K] [Algebra k K]
    (ψ : Localization.Away (MvPolynomial.rename (some : σ → Option σ) g) →ₐ[k] K) :
    (∀ a ∈ Ideal.span {algebraMap (MvPolynomial (Option σ) k) (Localization.Away (MvPolynomial.rename
      (some : σ → Option σ) g)) (MvPolynomial.X none ^ 2 - MvPolynomial.rename some f)}, ψ a = 0) ↔
      (awayPointsEquiv (Option σ) (MvPolynomial.rename some g) K ψ).1 none ^ 2 =
        MvPolynomial.aeval ((awayPointsEquiv (Option σ) (MvPolynomial.rename some g) K ψ).1 ∘ some) f := by
  have e : ∀ p : MvPolynomial (Option σ) k, ψ (algebraMap _ _ p) =
      MvPolynomial.aeval (awayPointsEquiv (Option σ) (MvPolynomial.rename some g) K ψ).1 p := fun p =>
    congrArg (fun φ => φ p) (MvPolynomial.aeval_unique (ψ.comp (IsScalarTower.toAlgHom k (MvPolynomial (Option σ) k)
      (Localization.Away (MvPolynomial.rename (some : σ → Option σ) g)))))
  constructor
  · intro h
    have h0 := h _ (Ideal.subset_span rfl)
    rw [e] at h0
    simpa [MvPolynomial.aeval_rename, sub_eq_zero] using h0
  · intro h a ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, e]
    simp [MvPolynomial.aeval_rename, h]

/-- **The points of the double cover are the `(c, y)` with `g(c) ≠ 0` and `y² = f(c)`.** -/
def coverAlgEquiv (σ : Type u) (g f : MvPolynomial σ k) (K : Type u) [Field K] [Algebra k K] :
    (coverRing σ g f →ₐ[k] K) ≃ {c : Option σ → K // MvPolynomial.aeval (c ∘ some) g ≠ 0 ∧
      c none ^ 2 = MvPolynomial.aeval (c ∘ some) f} :=
  (quotPointsEquiv _ _ K).trans <|
    (Equiv.subtypeEquiv (q := fun c : {c : Option σ → K // MvPolynomial.aeval c (MvPolynomial.rename some g) ≠ 0} =>
      c.1 none ^ 2 = MvPolynomial.aeval (c.1 ∘ some) f)
      (awayPointsEquiv (Option σ) (MvPolynomial.rename some g) K) (kills_span_iff σ g f K)).trans
    { toFun := fun c => ⟨c.1.1, by
          have h1 := c.1.2
          rw [MvPolynomial.aeval_rename] at h1
          exact ⟨h1, c.2⟩⟩
      invFun := fun c => ⟨⟨c.1, by rw [MvPolynomial.aeval_rename]; exact c.2.1⟩, c.2.2⟩
      left_inv := fun c => rfl
      right_inv := fun c => rfl }

/-- **The `K`-points of the double cover.** -/
def coverPointsEquiv (σ : Type u) (g f : MvPolynomial σ k) (K : Type u) [Field K] [Algebra k K] :
    {x : Spec (.of K) ⟶ Spec (.of (coverRing σ g f)) //
      x ≫ Spec.map (CommRingCat.ofHom (algebraMap k (coverRing σ g f))) = Spec.map (CommRingCat.ofHom (algebraMap k K))} ≃
      {c : Option σ → K // MvPolynomial.aeval (c ∘ some) g ≠ 0 ∧ c none ^ 2 = MvPolynomial.aeval (c ∘ some) f} :=
  (specPointsEquiv (coverRing σ g f) K).trans (coverAlgEquiv σ g f K)

/-! ## The character sum as a difference of point counts -/

variable (σ : Type u) [Fintype σ] [DecidableEq σ] (g f : MvPolynomial σ k) (K : Type u) [Field K] [Fintype K]
  [DecidableEq K] [Algebra k K]

theorem card_arrangementPoints :
    Nat.card {x : Spec (.of K) ⟶ Spec (.of (arrRing σ g)) //
      x ≫ Spec.map (CommRingCat.ofHom (algebraMap k (arrRing σ g))) = Spec.map (CommRingCat.ofHom (algebraMap k K))} =
      (Finset.univ.filter fun c : σ → K => MvPolynomial.aeval c g ≠ 0).card := by
  rw [Nat.card_congr (arrangementPointsEquiv σ g K), Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Splitting a point of the cover into its base point and its square root. -/
def coverSigma : {c : Option σ → K // MvPolynomial.aeval (c ∘ some) g ≠ 0 ∧ c none ^ 2 = MvPolynomial.aeval (c ∘ some) f} ≃
    Σ c : {c : σ → K // MvPolynomial.aeval c g ≠ 0}, {y : K // y ^ 2 = MvPolynomial.aeval c.1 f} where
  toFun x := ⟨⟨x.1 ∘ some, x.2.1⟩, ⟨x.1 none, x.2.2⟩⟩
  invFun p := ⟨fun o => Option.elim o p.2.1 p.1.1, ⟨p.1.2, p.2.2⟩⟩
  left_inv x := Subtype.ext (funext fun o => by cases o <;> rfl)
  right_inv p := rfl

theorem card_coverPoints :
    Nat.card {x : Spec (.of K) ⟶ Spec (.of (coverRing σ g f)) //
      x ≫ Spec.map (CommRingCat.ofHom (algebraMap k (coverRing σ g f))) = Spec.map (CommRingCat.ofHom (algebraMap k K))} =
      ∑ c ∈ Finset.univ.filter (fun c : σ → K => MvPolynomial.aeval c g ≠ 0),
        (Finset.univ.filter fun y : K => y ^ 2 = MvPolynomial.aeval c f).card := by
  rw [Nat.card_congr ((coverPointsEquiv σ g f K).trans (coverSigma σ g f K)), Nat.card_eq_fintype_card,
    Fintype.card_sigma, Finset.sum_subtype (Finset.univ.filter fun c : σ → K => MvPolynomial.aeval c g ≠ 0)
      (p := fun c : σ → K => MvPolynomial.aeval c g ≠ 0) (fun c => by simp)]
  exact Finset.sum_congr rfl fun c _ => Fintype.card_subtype _

/-- **The character sum is the difference of two point counts**: `Σ_{g(c) ≠ 0} χ_K(f(c)) = #V_{g,f}(K) − #U_g(K)`. -/
theorem sum_quadraticChar_eq_card_sub_card (hK : ringChar K ≠ 2) :
    ∑ c ∈ Finset.univ.filter (fun c : σ → K => MvPolynomial.aeval c g ≠ 0), quadraticChar K (MvPolynomial.aeval c f) =
      (Nat.card {x : Spec (.of K) ⟶ Spec (.of (coverRing σ g f)) //
        x ≫ Spec.map (CommRingCat.ofHom (algebraMap k (coverRing σ g f))) = Spec.map (CommRingCat.ofHom (algebraMap k K))} : ℤ) -
      Nat.card {x : Spec (.of K) ⟶ Spec (.of (arrRing σ g)) //
        x ≫ Spec.map (CommRingCat.ofHom (algebraMap k (arrRing σ g))) = Spec.map (CommRingCat.ofHom (algebraMap k K))} := by
  rw [card_coverPoints, card_arrangementPoints, Nat.cast_sum, Finset.card_eq_sum_ones, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h := quadraticChar_card_sqrts hK (MvPolynomial.aeval c f)
  rw [Set.toFinset_ofPred] at h
  rw [h]
  push_cast
  ring

end RH.TwinEveryDegree.AffinePoints

end

#print axioms RH.TwinEveryDegree.AffinePoints.specPointsEquiv
#print axioms RH.TwinEveryDegree.AffinePoints.card_arrangementPoints
#print axioms RH.TwinEveryDegree.AffinePoints.card_coverPoints
#print axioms RH.TwinEveryDegree.AffinePoints.sum_quadraticChar_eq_card_sub_card
