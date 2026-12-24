import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_mem_rationalHomSet_apply_map_eq_map_apply
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_mem_rationalEndSubring_iff_mem_rationalHomSet
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_rationalEndSubring_baseChange_eq_of_frobenius_eq_smul
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_subfield_model_frobenius_eq_smul_rationalEndSubring_equiv
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_ringEquiv_rationalEndSubring_apply_eq_of_variableChange_smul_eq
import Vendor.FLT.Theorems.Thm_ModularCurve_pow_q_sq_eq_self_of_mem_ssJSet
import Vendor.FLT.Theorems.Thm_ModularCurve_mem_ssJSet_map_of_isAlgClosed
import Vendor.Whole.Dec23.DeuringBridge.PizerRamified
import Vendor.Whole.Dec23.FltInputs.FromFlt

/-!
# Deuring's Frobenius criterion over every algebraically closed field

`RH.OggShtuka.DeuringFrobenius` quantifies over every algebraically closed `κ` of characteristic `p`;
`RH.OggShtuka.deuringFrobenius_every_prime` proves the criterion for `κ` algebraic over `𝔽_p`. This file passes between
the two through a curve over a finite field.

* **Rational maps between the points over `k₀` and over `k`**, for a tower `F → k₀ → k` with `k₀` algebraically closed
  and curves over `F`:
  - a rational map over `k` that vanishes on the points over `k₀` is zero (`eq_zero_of_forall_map`);
  - a rational map over `k` restricts to one over `k₀` with the same formula (`exists_restrict`);
  - with the Fermat tree's extension `exists_mem_rationalHomSet_apply_map_eq_map_apply`, the endomorphisms with
    coefficients in `F` have a square root of `−n` over `k₀` exactly when over `k` (`exists_mul_self_eq_neg_iff`).
* **A model over a finite field** (`exists_frobenius_model`): a supersingular `j` over the algebraic closure of `𝔽_p` is
  `j(W)` for `W` over a finite field `K` on which the `|K|`-power Frobenius is a scalar; the scalar persists over any
  larger algebraically closed field (`map_frobenius_eq_smul`), so every endomorphism there has coefficients in `K`.
* **The criterion** (`deuringFrobenius`): `RH.OggShtuka.DeuringFrobenius`, with no hypothesis.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open WeierstrassCurve.Affine

namespace RH.FltInputs

section Descent

variable {F k₀ k : Type*} [Field F] [Field k₀] [Field k] [Algebra F k₀] [Algebra F k] [Algebra k₀ k]
  [IsScalarTower F k₀ k] [DecidableEq k₀] [DecidableEq k]

/-- **Evaluating a bivariate polynomial commutes with the field map.** For `q` with coefficients in `F` and a tower
`F → k₀ → k`, evaluating `q` over `k` at the image of `(x, y)` is the image of its value over `k₀`. On the proof path:
it carries the formula of a rational map over `k` back to `k₀` in `exists_restrict`. -/
theorem evalEvalBC_algebraMap (q : Polynomial (Polynomial F)) (x y : k₀) :
    WeierstrassCurve.evalEvalBC k q (algebraMap k₀ k x) (algebraMap k₀ k y) =
      algebraMap k₀ k (WeierstrassCurve.evalEvalBC k₀ q x y) := by
  unfold WeierstrassCurve.evalEvalBC
  rw [IsScalarTower.algebraMap_eq F k₀ k, ← Polynomial.mapRingHom_comp, ← Polynomial.map_map,
    Polynomial.map_mapRingHom_evalEval]

/-- **Every `x` is the first coordinate of a point.** Over an algebraically closed `k₀`, an elliptic curve with
coefficients in `F` has a point `(x, y)` for every `x`. On the proof path: the points it gives keep a rational map that
vanishes on the `k₀`-points from having a formula (`eq_zero_of_forall_map`). -/
theorem exists_nonsingular [IsAlgClosed k₀] (W : WeierstrassCurve F) [W.IsElliptic] (x : k₀) :
    ∃ y : k₀, (W.baseChange k₀).toAffine.Nonsingular x y := by
  haveI := P2MW.S_WeierstrassCurve_exists_mem_rationalHomSet_apply_map_eq_map_apply.WeierstrassCurve.RatHomExtend.isElliptic_baseChange k₀ W
  have hdeg : ((W.baseChange k₀).toAffine.polynomial.map (Polynomial.evalRingHom x)).degree ≠ 0 := by
    rw [WeierstrassCurve.Affine.monic_polynomial.degree_map, WeierstrassCurve.Affine.degree_polynomial]
    norm_num
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨y, ((W.baseChange k₀).toAffine.equation_iff_nonsingular).mp ?_⟩
  rw [Polynomial.IsRoot.def, Polynomial.map_evalRingHom_eval] at hy
  exact hy

/-- **A rational map that vanishes on the points over `k₀` is zero.** For a tower `F → k₀ → k` with `k₀`
algebraically closed and `ψ` a rational map over `k` with coefficients in `F` between curves over `F`, if `ψ` sends
every point over `k₀` to `0`, then `ψ = 0`: a nonzero rational map has a formula away from finitely many `x`, and the
formula never gives `0`. On the proof path: an identity of endomorphisms proved on the points over the algebraic closure
of `𝔽_p` holds on the points over `κ`. -/
theorem eq_zero_of_forall_map [IsAlgClosed k₀] {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic]
    {ψ : (W₁.baseChange k).toAffine.Point →+ (W₂.baseChange k).toAffine.Point}
    (hψ : ψ ∈ WeierstrassCurve.rationalHomSet k W₁ W₂)
    (h0 : ∀ P : (W₁.baseChange k₀).toAffine.Point,
      ψ (Point.map (W' := W₁) (IsScalarTower.toAlgHom F k₀ k) P) = 0) : ψ = 0 := by
  rcases hψ with h | ⟨nX, dX, nY, dY, B, hB, h⟩
  · exact h
  exfalso
  have hB₀ : (algebraMap k₀ k ⁻¹' B).Finite := hB.preimage (algebraMap k₀ k).injective.injOn
  obtain ⟨x, hx⟩ := hB₀.infinite_compl.nonempty
  obtain ⟨y, hy⟩ := exists_nonsingular W₁ x
  have hz := h0 (.some x y hy)
  rw [Point.map_some] at hz
  obtain ⟨-, -, h', he⟩ := h _ _ ((W₁.toAffine.baseChange_nonsingular
    (IsScalarTower.toAlgHom F k₀ k).injective x y).mpr hy) hx
  rw [he] at hz
  exact Point.some_ne_zero _ hz

/-- **A rational map over `k` with coefficients in `F` restricts to the points over `k₀`.** For a tower `F → k₀ → k`
with `k₀` algebraically closed and elliptic `W₁`, `W₂` over `F`, every `α` in `rationalHomSet k W₁ W₂` sends the points
over `k₀` to points over `k₀`, by a map `α₀` in `rationalHomSet k₀ W₁ W₂` with the same formula. Off finitely many `x`
the formula has values in `k₀`; the points `P` with `α(P)` over `k₀` form a subgroup with finite complement in an
infinite group, so they are all the points. On the proof path: it brings a square root of `−p` in the endomorphism ring
over `κ` down to the algebraic closure of `𝔽_p`. -/
theorem exists_restrict [IsAlgClosed k₀] {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    {α : (W₁.baseChange k).toAffine.Point →+ (W₂.baseChange k).toAffine.Point}
    (hα : α ∈ WeierstrassCurve.rationalHomSet k W₁ W₂) :
    ∃ α₀ ∈ WeierstrassCurve.rationalHomSet k₀ W₁ W₂, ∀ P : (W₁.baseChange k₀).toAffine.Point,
      α (Point.map (W' := W₁) (IsScalarTower.toAlgHom F k₀ k) P) =
        Point.map (W' := W₂) (IsScalarTower.toAlgHom F k₀ k) (α₀ P) := by
  classical
  set ι := IsScalarTower.toAlgHom F k₀ k with hι
  rcases hα with h0 | ⟨nX, dX, nY, dY, B, hB, h⟩
  · refine ⟨0, WeierstrassCurve.zero_mem_rationalHomSet k₀ W₁ W₂, fun P => ?_⟩
    rw [h0, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, map_zero]
  set B₀ := algebraMap k₀ k ⁻¹' B with hB₀def
  have hB₀ : B₀.Finite := hB.preimage (algebraMap k₀ k).injective.injOn
  have key : ∀ (x y : k₀) (hxy : (W₁.baseChange k₀).toAffine.Nonsingular x y), x ∉ B₀ →
      WeierstrassCurve.evalEvalBC k₀ dX x y ≠ 0 ∧ WeierstrassCurve.evalEvalBC k₀ dY x y ≠ 0 ∧
      ∃ h' : (W₂.baseChange k₀).toAffine.Nonsingular
          (WeierstrassCurve.evalEvalBC k₀ nX x y / WeierstrassCurve.evalEvalBC k₀ dX x y)
          (WeierstrassCurve.evalEvalBC k₀ nY x y / WeierstrassCurve.evalEvalBC k₀ dY x y),
        α (Point.map (W' := W₁) ι (.some x y hxy)) = Point.map (W' := W₂) ι (.some _ _ h') := by
    intro x y hxy hx
    obtain ⟨h1, h2, h', he⟩ := h _ _ ((W₁.toAffine.baseChange_nonsingular ι.injective x y).mpr hxy) hx
    have e : ∀ q : Polynomial (Polynomial F),
        WeierstrassCurve.evalEvalBC k q (ι x) (ι y) = algebraMap k₀ k (WeierstrassCurve.evalEvalBC k₀ q x y) :=
      fun q => evalEvalBC_algebraMap q x y
    rw [e] at h1 h2
    have hX : WeierstrassCurve.evalEvalBC k nX (ι x) (ι y) / WeierstrassCurve.evalEvalBC k dX (ι x) (ι y) =
        ι (WeierstrassCurve.evalEvalBC k₀ nX x y / WeierstrassCurve.evalEvalBC k₀ dX x y) := by
      rw [e, e, map_div₀]; rfl
    have hY : WeierstrassCurve.evalEvalBC k nY (ι x) (ι y) / WeierstrassCurve.evalEvalBC k dY (ι x) (ι y) =
        ι (WeierstrassCurve.evalEvalBC k₀ nY x y / WeierstrassCurve.evalEvalBC k₀ dY x y) := by
      rw [e, e, map_div₀]; rfl
    have h'₀ : (W₂.baseChange k₀).toAffine.Nonsingular
        (WeierstrassCurve.evalEvalBC k₀ nX x y / WeierstrassCurve.evalEvalBC k₀ dX x y)
        (WeierstrassCurve.evalEvalBC k₀ nY x y / WeierstrassCurve.evalEvalBC k₀ dY x y) := by
      rw [← W₂.toAffine.baseChange_nonsingular ι.injective, ← hX, ← hY]; exact h'
    refine ⟨fun h0 => h1 (by rw [h0, map_zero]), fun h0 => h2 (by rw [h0, map_zero]), h'₀, ?_⟩
    rw [Point.map_some, Point.map_some, he, Point.some.injEq]
    exact ⟨hX, hY⟩
  let S : AddSubgroup (W₁.baseChange k₀).toAffine.Point :=
    (Point.map (W' := W₂) ι).range.comap (α.comp (Point.map (W' := W₁) ι))
  have hS : ((S : Set (W₁.baseChange k₀).toAffine.Point)ᶜ).Finite := by
    refine (hB₀.biUnion fun c _ =>
      P2MW.S_WeierstrassCurve_exists_mem_rationalHomSet_apply_map_eq_map_apply.WeierstrassCurve.RatHomExtend.finite_setOf_X_eq
        k₀ W₁ c).subset ?_
    intro P hP
    rcases P with _ | ⟨x, y, hxy⟩
    · exact absurd S.zero_mem hP
    · by_cases hx : x ∈ B₀
      · exact Set.mem_biUnion hx ⟨x, y, hxy, rfl, rfl⟩
      · exfalso
        apply hP
        obtain ⟨-, -, h', he⟩ := key x y hxy hx
        exact ⟨_, he.symm⟩
  haveI := P2MW.S_WeierstrassCurve_exists_mem_rationalHomSet_apply_map_eq_map_apply.WeierstrassCurve.RatHomExtend.infinite_point
    k₀ W₁
  have htop := P2MW.S_WeierstrassCurve_exists_mem_rationalHomSet_apply_map_eq_map_apply.WeierstrassCurve.RatHomExtend.eq_top_of_finite_compl
    S hS
  have hall : ∀ P, ∃ Q, Point.map (W' := W₂) ι Q = α (Point.map (W' := W₁) ι P) := fun P => by
    have : P ∈ S := htop ▸ AddSubgroup.mem_top P
    exact this
  choose g hg using hall
  have hinj := Point.map_injective (W' := W₂) ι
  let α₀ : (W₁.baseChange k₀).toAffine.Point →+ (W₂.baseChange k₀).toAffine.Point :=
    AddMonoidHom.mk' g fun P Q => hinj (by rw [map_add, hg, hg, hg, map_add, map_add])
  refine ⟨α₀, Or.inr ⟨nX, dX, nY, dY, B₀, hB₀, fun x y hxy hx => ?_⟩, fun P => (hg P).symm⟩
  obtain ⟨h1, h2, h', he⟩ := key x y hxy hx
  refine ⟨h1, h2, h', hinj ?_⟩
  show Point.map (W' := W₂) ι (g (.some x y hxy)) = _
  rw [hg, he]

/-- **A square root of `−n` passes between the two fields.** For a tower `F → k₀ → k` of algebraically closed `k₀`, `k`
and an elliptic `W` over `F`: the endomorphisms of `W` with coefficients in `F` acting on the points over `k₀` contain
an element with square `−n` exactly when those acting on the points over `k` do. One way, the Fermat tree's
`exists_mem_rationalHomSet_apply_map_eq_map_apply` extends the map from `k₀` to `k`, and the square of the extension is
`−n` because `φ² + n` vanishes on the points over `k₀` (`eq_zero_of_forall_map`); the other way, `exists_restrict`
restricts it, and the square of the restriction is `−n` because the map of points is injective. On the proof path: it
is `EndHasSqrtNeg` read over the algebraic closure of `𝔽_p` and over `κ`, for a curve with coefficients in a finite
field. -/
theorem exists_mul_self_eq_neg_iff [IsAlgClosed k₀] [IsAlgClosed k] (W : WeierstrassCurve F) [W.IsElliptic]
    (n : ℕ) :
    (∃ φ ∈ WeierstrassCurve.rationalEndSubring k₀ W,
        φ * φ = -(n : AddMonoid.End (W.baseChange k₀).toAffine.Point)) ↔
      ∃ φ ∈ WeierstrassCurve.rationalEndSubring k W,
        φ * φ = -(n : AddMonoid.End (W.baseChange k).toAffine.Point) := by
  constructor
  · rintro ⟨φ, hφ, hφφ⟩
    rw [WeierstrassCurve.mem_rationalEndSubring_iff_mem_rationalHomSet] at hφ
    obtain ⟨α, hα, hαφ⟩ := WeierstrassCurve.exists_mem_rationalHomSet_apply_map_eq_map_apply k₀ k W W hφ
    let α' : AddMonoid.End (W.baseChange k).toAffine.Point := α
    have hαR : α' ∈ WeierstrassCurve.rationalEndSubring k W := Subring.subset_closure hα
    refine ⟨α', hαR, ?_⟩
    have hψ : (α' * α' + (n : AddMonoid.End (W.baseChange k).toAffine.Point)) ∈
        WeierstrassCurve.rationalEndSubring k W :=
      add_mem (mul_mem hαR hαR) (natCast_mem _ n)
    rw [WeierstrassCurve.mem_rationalEndSubring_iff_mem_rationalHomSet] at hψ
    have hP : ∀ P, φ (φ P) = -(n • P) := fun P =>
      congrArg (fun f : AddMonoid.End (W.baseChange k₀).toAffine.Point => f P) hφφ
    have h0 := eq_zero_of_forall_map hψ fun P => by
      show α (α (Point.map (W' := W) (IsScalarTower.toAlgHom F k₀ k) P)) +
        n • Point.map (W' := W) (IsScalarTower.toAlgHom F k₀ k) P = 0
      rw [hαφ, hαφ]
      erw [hP]
      rw [map_neg, map_nsmul, neg_add_cancel]
    exact eq_neg_of_add_eq_zero_left h0
  · rintro ⟨α, hα, hαα⟩
    rw [WeierstrassCurve.mem_rationalEndSubring_iff_mem_rationalHomSet] at hα
    obtain ⟨α₀, hα₀, hαα₀⟩ := exists_restrict (k₀ := k₀) hα
    let α₀' : AddMonoid.End (W.baseChange k₀).toAffine.Point := α₀
    refine ⟨α₀', Subring.subset_closure hα₀, ?_⟩
    have hP : ∀ Q, α (α Q) = -(n • Q) := fun Q =>
      congrArg (fun f : AddMonoid.End (W.baseChange k).toAffine.Point => f Q) hαα
    refine AddMonoidHom.ext fun P => Point.map_injective (W' := W) (IsScalarTower.toAlgHom F k₀ k) ?_
    show Point.map (W' := W) (IsScalarTower.toAlgHom F k₀ k) (α₀ (α₀ P)) =
      Point.map (W' := W) (IsScalarTower.toAlgHom F k₀ k) (-(n • P))
    rw [← hαα₀, ← hαα₀]
    erw [hP]
    rw [map_neg, map_nsmul]

end Descent

/-! ## Frobenius as a scalar, over the finite field of a model -/

/-- **Frobenius is a scalar on the points over `κ` once it is one over `L`.** For a finite field `K`, a tower
`K → L → κ` of algebraically closed fields and an elliptic `W` over `K`: if the `|K|`-power Frobenius `σ` of `L` acts on
the points of `W` over `L` as multiplication by `a`, then the `|K|`-power Frobenius `τ` of `κ` acts on the points over
`κ` as multiplication by `a`. `τ − a` is a rational endomorphism with coefficients in `K` that vanishes on the points
over `L` (`eq_zero_of_forall_map`). On the proof path: with it the Fermat tree's
`rationalEndSubring_baseChange_eq_of_frobenius_eq_smul` holds over `κ`, so every endomorphism over `κ` has coefficients
in `K`. -/
theorem map_frobenius_eq_smul {K L κ : Type*} [Field K] [Fintype K] [Field L] [Field κ] [Algebra K L]
    [Algebra K κ] [Algebra L κ] [IsScalarTower K L κ] [IsAlgClosed L] [IsAlgClosed κ] [DecidableEq L]
    [DecidableEq κ] (W : WeierstrassCurve K) [W.IsElliptic] (σ : L →ₐ[K] L)
    (hσ : ∀ x : L, σ x = x ^ Fintype.card K) (τ : κ →ₐ[K] κ) (hτ : ∀ x : κ, τ x = x ^ Fintype.card K) (a : ℤ)
    (ha : ∀ P : (W.baseChange L).toAffine.Point, Point.map (W' := W) σ P = a • P) :
    ∀ P : (W.baseChange κ).toAffine.Point, Point.map (W' := W) τ P = a • P := by
  let f : AddMonoid.End (W.baseChange κ).toAffine.Point := Point.map (W' := W) τ
  have hf : f ∈ WeierstrassCurve.rationalEndSubring κ W :=
    WeierstrassCurve.map_mem_rationalEndSubring_of_pow κ W τ _ hτ
  have hψ : f - a • 1 ∈ WeierstrassCurve.rationalEndSubring κ W :=
    sub_mem hf (zsmul_mem (one_mem _) a)
  rw [WeierstrassCurve.mem_rationalEndSubring_iff_mem_rationalHomSet] at hψ
  have hcomm : τ.comp (IsScalarTower.toAlgHom K L κ) = (IsScalarTower.toAlgHom K L κ).comp σ := by
    ext x
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', hτ, hσ, map_pow]
  have h0 := eq_zero_of_forall_map (k₀ := L) hψ fun P => by
    show Point.map (W' := W) τ (Point.map (W' := W) (IsScalarTower.toAlgHom K L κ) P) -
      a • Point.map (W' := W) (IsScalarTower.toAlgHom K L κ) P = 0
    rw [Point.map_map, hcomm, ← Point.map_map, ha, map_zsmul, sub_self]
  intro P
  have := congrArg (fun g : AddMonoid.End (W.baseChange κ).toAffine.Point => g P) h0
  exact sub_eq_zero.mp this

set_option backward.isDefEq.respectTransparency.types false in
open P2MW.S_WeierstrassCurve_exists_subfield_model_frobenius_eq_smul_rationalEndSubring_equiv.WeierstrassCurve.ADGlue in
/-- **A supersingular `j` has a model over a finite field on which Frobenius is a scalar.** Over an algebraically closed
`k` algebraic over `𝔽_p`, for `j` in the Fermat tree's `ssJSet p k` there are a finite subfield `K` of `k`, an elliptic
`W` over `K` with `j(W) = j`, and an integer `a` such that the `|K|`-power Frobenius `σ` of `k` acts on the points of `W`
over `k` as multiplication by `a`. `W` is `ofJ j` over `𝔽_p(j)`, moved to the field fixed by a power of Frobenius given by
the Fermat tree's `exists_iterate_frobenius_eq_smul_of_forall_nsmul_char_eq_zero`, as in its
`exists_subfield_model_frobenius_eq_smul_rationalEndSubring_equiv`, which does not record `j(W)`. On the proof path: it is
the curve over a finite field through which `DeuringFrobenius` passes from `κ` to the algebraic closure of `𝔽_p`. -/
theorem exists_frobenius_model {k : Type*} [Field k] [IsAlgClosed k] [DecidableEq k]
    (p : ℕ) [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k]
    (j : k) (hj : j ∈ ModularCurve.ssJSet p k) :
    ∃ (K : Subfield k) (_ : Fintype K) (W : WeierstrassCurve K) (_ : W.IsElliptic)
      (σ : k →ₐ[K] k) (a : ℤ),
      (∀ x : k, σ x = x ^ Fintype.card K) ∧
      (∀ P : (W.baseChange k).toAffine.Point, Point.map (W' := W) σ P = a • P) ∧
      (W.baseChange k).j = j := by
  classical
  let K₀ : IntermediateField (ZMod p) k := IntermediateField.adjoin (ZMod p) {j}
  haveI : FiniteDimensional (ZMod p) K₀ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := ZMod p) j).isIntegral
  haveI : Finite K₀ := Module.finite_of_finite (ZMod p)
  letI : Fintype K₀ := Fintype.ofFinite K₀
  haveI : CharP K₀ p := (Algebra.charP_iff K₀ k p).mpr inferInstance
  haveI : Algebra.IsAlgebraic K₀ k := isAlgebraic_subfield p K₀.toSubfield
  let j₀ : K₀ := ⟨j, IntermediateField.mem_adjoin_simple_self (ZMod p) j⟩
  let W₀ : WeierstrassCurve K₀ := WeierstrassCurve.ofJ j₀
  haveI hW₀ : W₀.IsElliptic := by change (WeierstrassCurve.ofJ j₀).IsElliptic; infer_instance
  haveI : (W₀.baseChange k).IsElliptic := WeierstrassCurve.instIsEllipticMap W₀ (algebraMap K₀ k)
  have hjW : (W₀.baseChange k).j = j := by
    change (W₀.map (algebraMap K₀ k)).j = j
    rw [WeierstrassCurve.map_j, WeierstrassCurve.ofJ_j]; rfl
  obtain ⟨d, -, hcard⟩ := FiniteField.card K₀ p
  let σ₀ : k →ₐ[K₀] k :=
    { iterateFrobenius k p d with
      commutes' := fun x => by
        change (algebraMap K₀ k x) ^ p ^ (d : ℕ) = algebraMap K₀ k x
        rw [← map_pow, ← hcard, FiniteField.pow_card] }
  have hσ₀ : ∀ x : k, σ₀ x = x ^ Fintype.card K₀ := fun x => by
    change x ^ p ^ (d : ℕ) = _; rw [hcard]
  have h₀ : ∀ P : (W₀.baseChange k).toAffine.Point, p • P = 0 → P = 0 := hj (W₀.baseChange k) hjW
  obtain ⟨n, hn, a, hiter⟩ := WeierstrassCurve.exists_iterate_frobenius_eq_smul_of_forall_nsmul_char_eq_zero
    k p W₀ σ₀ hσ₀ h₀
  have hdn : 0 < (d : ℕ) * n := Nat.mul_pos d.pos hn
  obtain ⟨instK, hcardK⟩ := exists_fintype_card_fixedSubfield (k := k) p ((d : ℕ) * n) hdn
  let K : Subfield k := fixedSubfield (iterateFrobenius k p ((d : ℕ) * n))
  have hK₀K : K₀.toSubfield ≤ K := by
    intro x hx
    change (iterateFrobenius k p ((d : ℕ) * n)) x = x
    rw [iterateFrobenius_def, pow_mul]
    have hx1 : x ^ p ^ (d : ℕ) = x := by
      have := FiniteField.pow_card (⟨x, hx⟩ : K₀)
      rw [hcard] at this
      exact congrArg Subtype.val this
    exact pow_pow_eq_self_of_pow_eq_self x _ hx1 n
  let i : K₀.toSubfield →+* K := Subfield.inclusion hK₀K
  let W : WeierstrassCurve K := W₀.map i
  let σ : k →ₐ[K] k :=
    { iterateFrobenius k p ((d : ℕ) * n) with
      commutes' := fun x => x.2 }
  have hσ : ∀ x : k, σ x = x ^ @Fintype.card K instK := fun x => by
    rw [hcardK]; exact iterateFrobenius_def p _ x
  have hσx : ∀ x : k, σ x = (σ₀ ^ n) x := by
    intro x
    rw [AlgHom.coe_pow]
    change x ^ p ^ ((d : ℕ) * n) = (fun y : k => y ^ p ^ (d : ℕ))^[n] x
    rw [iterate_pow_eq, ← pow_mul]
  have ha : ∀ P : (W.baseChange k).toAffine.Point, Point.map (W' := W) σ P = a • P := by
    intro P
    have h1 := hiter P
    rw [iterate_map W₀ σ₀ n P] at h1
    refine Eq.trans ?_ h1
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · rw [Point.map_some]
      erw [Point.map_some]
      congr 1 <;> exact hσx _
  exact ⟨K, instK, W, inferInstance, σ, a, hσ, ha, hjW⟩

/-! ## `EndHasSqrtNeg` through ring maps and base change -/

/-- **`EndHasSqrtNeg` as a statement about the subring.** The endomorphism ring of `X` contains a square root of `−p`
exactly when some `φ` in `rationalEndSubring k X` has `φ ∘ φ = −p`. On the proof path: it lets the square root be moved
between the endomorphism rings of a curve over `κ` and over the algebraic closure of `𝔽_p`. -/
theorem endHasSqrtNeg_iff_exists {k : Type} [Field k] [DecidableEq k] (X : WeierstrassCurve k) (p : ℕ) :
    RH.OggShtuka.EndHasSqrtNeg k X p ↔ ∃ φ ∈ WeierstrassCurve.rationalEndSubring k X,
      φ * φ = -(p : AddMonoid.End (X.baseChange k).toAffine.Point) := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, φ.2, ?_⟩
    have := congrArg Subtype.val hφ
    simpa using this
  · rintro ⟨φ, hφ, hφφ⟩
    exact ⟨⟨φ, hφ⟩, Subtype.ext (by simpa using hφφ)⟩

/-- **`EndHasSqrtNeg` for a base change whose endomorphisms are defined over the small field.** For `W` over `K` with
`rationalEndSubring k (W ⊗ k) = rationalEndSubring k W`, the endomorphism ring of `W ⊗ k` contains a square root of
`−p` exactly when the endomorphisms with coefficients in `K` do. On the proof path: it reads `EndHasSqrtNeg` on the model
over the finite field, over `κ` and over the algebraic closure of `𝔽_p`. -/
theorem endHasSqrtNeg_baseChange_iff {K k : Type} [Field K] [Field k] [Algebra K k] [DecidableEq k]
    (W : WeierstrassCurve K) (p : ℕ)
    (hE : WeierstrassCurve.rationalEndSubring k (W.baseChange k) = WeierstrassCurve.rationalEndSubring k W) :
    RH.OggShtuka.EndHasSqrtNeg k (W.baseChange k) p ↔ ∃ φ ∈ WeierstrassCurve.rationalEndSubring k W,
      φ * φ = -(p : AddMonoid.End (W.baseChange k).toAffine.Point) := by
  rw [endHasSqrtNeg_iff_exists]
  constructor
  · rintro ⟨φ, hφ, hφφ⟩
    exact ⟨φ, by rw [← hE]; exact hφ, hφφ⟩
  · rintro ⟨φ, hφ, hφφ⟩
    exact ⟨φ, by rw [hE]; exact hφ, hφφ⟩

/-- **`EndHasSqrtNeg` is carried by a ring isomorphism of endomorphism rings.** On the proof path: with the Fermat tree's
`exists_ringEquiv_rationalEndSubring_apply_eq_of_variableChange_smul_eq` it passes along a change of variables, from the
model to the given curve over `κ`. -/
theorem endHasSqrtNeg_congr {k : Type} [Field k] [DecidableEq k] {X Y : WeierstrassCurve k} (p : ℕ)
    (e : ↥(WeierstrassCurve.rationalEndSubring k X) ≃+* ↥(WeierstrassCurve.rationalEndSubring k Y)) :
    RH.OggShtuka.EndHasSqrtNeg k X p ↔ RH.OggShtuka.EndHasSqrtNeg k Y p := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨e φ, by rw [← map_mul, hφ, map_neg, map_natCast]⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨e.symm φ, by rw [← map_mul, hφ, map_neg, map_natCast]⟩

/-! ## Deuring's Frobenius criterion over every algebraically closed field -/

/-- **Deuring's Frobenius criterion.** `RH.OggShtuka.DeuringFrobenius`: for every prime `p` and every algebraically
closed field `κ` of characteristic `p`, a supersingular curve `X` over `κ` (no point of order `p`) has `j(X)^p = j(X)`
exactly when its endomorphism ring contains a square root of `−p`.

The proof passes to `L`, the algebraic closure of `𝔽_p`, embedded in `κ`. `j(X)` is supersingular, so
`j(X)^(p²) = j(X)` (the Fermat tree's `pow_q_sq_eq_self_of_mem_ssJSet`) and `j(X)` comes from some `j₀` in `L`, again
supersingular. `exists_frobenius_model` gives a finite subfield `K` of `L` and a curve `W` over `K` with `j(W) = j₀` on
which the `|K|`-power Frobenius is a scalar over `L`, and so over `κ` (`map_frobenius_eq_smul`); then every endomorphism of
`W` over `L` or over `κ` has coefficients in `K` (`rationalEndSubring_baseChange_eq_of_frobenius_eq_smul`), and such
endomorphisms have a square root of `−p` over `L` exactly when over `κ` (`exists_mul_self_eq_neg_iff`). Over `L` the
criterion is `RH.OggShtuka.deuringFrobenius_every_prime`, with its three inputs supplied by `RH.FltInputs`; `W ⊗ κ` is a
change of variables of `X`, which carries the square root (`endHasSqrtNeg_congr`), and `j(W ⊗ L)^p = j(W ⊗ L)` exactly
when `j(X)^p = j(X)`.

On the proof path: `DeuringFrobenius` is a node of `RH.OggShtuka.OggRings`, Ogg's statement in the endomorphism rings;
it is a hypothesis of `oggRings_of_flt`, `oggRings_of_deuring`, `containsSqrtNeg_of_monster`,
`monster_of_containsSqrtNeg`, `j_frob_iff_containsSqrtNeg` and `ogg_rings_curve`. -/
theorem deuringFrobenius : RH.OggShtuka.DeuringFrobenius := by
  intro p _ κ _ _ _ _ X _ hss
  classical
  letI : Algebra (ZMod p) κ := ZMod.algebra κ p
  let L : Type := AlgebraicClosure (ZMod p)
  letI : Algebra L κ := (IsAlgClosed.lift : L →ₐ[ZMod p] κ).toRingHom.toAlgebra
  have hjss : X.j ∈ ModularCurve.ssJSet p κ := RH.OggShtuka.mem_ssJSet_of_supersingular p X hss
  have hjpow : X.j ^ p ^ 2 = X.j := ModularCurve.pow_q_sq_eq_self_of_mem_ssJSet p hjss
  obtain ⟨j₀, hj₀⟩ := P2MW.S_ModularCurve_mem_ssJSet_map_of_isAlgClosed.GaussPencil.SST.mem_range_of_pow_eq
    (q := p) (algebraMap L κ) X.j ⟨2, two_pos, hjpow⟩
  have hj₀ss : j₀ ∈ ModularCurve.ssJSet p L :=
    P2MW.S_ModularCurve_mem_ssJSet_map_of_isAlgClosed.GaussPencil.SST.mem_ssJSet_of_algebraMap_mem
      (q := p) j₀ (by rw [hj₀]; exact hjss)
  obtain ⟨K, instK, W, hW, σ, a, hσ, ha, hWj⟩ := exists_frobenius_model p j₀ hj₀ss
  letI : Algebra K κ := ((algebraMap L κ).comp (algebraMap K L)).toAlgebra
  haveI := IsScalarTower.of_algebraMap_eq (R := K) (S := L) (A := κ) fun _ => rfl
  haveI : CharP K p := (Algebra.charP_iff K L p).mpr inferInstance
  obtain ⟨m, -, hm⟩ := FiniteField.card K p
  let τ : κ →ₐ[K] κ :=
    { iterateFrobenius κ p m with
      commutes' := fun x => by
        change (algebraMap K κ x) ^ p ^ (m : ℕ) = algebraMap K κ x
        rw [← map_pow, ← hm, FiniteField.pow_card] }
  have hτ : ∀ x : κ, τ x = x ^ Fintype.card K := fun x => by
    change x ^ p ^ (m : ℕ) = _; rw [hm]
  have haκ := map_frobenius_eq_smul W σ hσ τ hτ a ha
  have hEκ := WeierstrassCurve.rationalEndSubring_baseChange_eq_of_frobenius_eq_smul W τ hτ a haκ
  have hEL := WeierstrassCurve.rationalEndSubring_baseChange_eq_of_frobenius_eq_smul W σ hσ a ha
  haveI : (W.baseChange L).IsElliptic := WeierstrassCurve.instIsEllipticMap W (algebraMap K L)
  haveI : (W.baseChange κ).IsElliptic := WeierstrassCurve.instIsEllipticMap W (algebraMap K κ)
  have hssL : ∀ P : (W.baseChange L).toAffine.Point, p • P = 0 → P = 0 := hj₀ss (W.baseChange L) hWj
  have hD := RH.OggShtuka.deuringFrobenius_every_prime
    RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder
    RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
    RH.FltInputs.modularCurve_ssPlaces_finite p L (W.baseChange L) hssL
  have hjL : X.j = algebraMap L κ (W.baseChange L).j := by rw [hWj, hj₀]
  have hjκ : (W.baseChange κ).j = X.j := by
    rw [hjL]
    show (W.map (algebraMap K κ)).j = algebraMap L κ (W.map (algebraMap K L)).j
    rw [WeierstrassCurve.map_j, WeierstrassCurve.map_j]
    rfl
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq (W.baseChange κ) X hjκ
  obtain ⟨e, -⟩ :=
    WeierstrassCurve.exists_ringEquiv_rationalEndSubring_apply_eq_of_variableChange_smul_eq (W.baseChange κ) X C hC
  have hjj : X.j ^ p = X.j ↔ (W.baseChange L).j ^ p = (W.baseChange L).j := by
    rw [hjL, ← map_pow, (algebraMap L κ).injective.eq_iff]
  rw [hjj, hD, endHasSqrtNeg_baseChange_iff W p hEL, exists_mul_self_eq_neg_iff (k₀ := L) (k := κ) W p,
    ← endHasSqrtNeg_baseChange_iff W p hEκ]
  exact endHasSqrtNeg_congr p e

end RH.FltInputs
