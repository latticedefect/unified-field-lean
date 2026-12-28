import Vendor.Whole.Dec14.FreyStitch.LAdicTrace
import Vendor.Whole.Dec14.FreyStitch.SpinCircle
import Vendor.FLT.P2M.Sol.S_WeierstrassCurve_Affine_Point_card_ker_eq_max_natDegree

/-!
# The trace of Frobenius is the point count: `#Fix(π) = d(1 − π)`

Let `W` be an elliptic curve over `𝔽_p`, `k ⊇ 𝔽_p` algebraically closed, and `π` the `p`-power Frobenius on `W(k)`.
The tree has two traces of `π`:
* the **degree trace** `t = d(1 + π) − 1 − p` of `WeilPos`, with `d` FLT's `x`-degree. It satisfies
  `π² − tπ + p = 0` (`WeilPos.frobenius_charPoly`), and it is the trace of the Galois Frobenius on every `E[n]`
  (`RH.FreyStitch.trace_det_frobenius_torsion`);
* the **point-count trace** `a = p + 1 − #W(𝔽_p)`, the FLT tree's `traceOfFrobenius`.

`RH.FreyStitch.frobeniusTrace_eq_traceOfFrobenius` proved `t = a` from one input, `#Fix(π) = d(1 − π)`. This file
proves the input, so `t = a` holds with no hypothesis. The proof never shows that `1 − π` is separable. It uses:
* **a kernel bound** (`card_ker_le_of_xRep`): an endomorphism whose `x`-coordinate is `u(x)/v(x)` (FLT's `XRep`) has
  at most `deg u = d` points in its kernel. This is the counting half of P2M's `card_ker_eq_max_natDegree`, which proves
  equality for separable maps. Without separability the roots of `u − a v` need not be distinct, and only `≤` remains;
* **kernels multiply at most under composition** (`card_ker_mul_le`);
* **the two counts**: `#Fix(π) = #W(𝔽_p)` (`RH.FreyStitch.natCard_fixed_frobeniusPoint`) and `#Fix(π²) = #W(𝔽_{p²})`
  (`natCard_fixed_frobeniusPoint_sq`). P2M's Hasse theorem gives `#W(𝔽_{p²}) = (p + 1)² − a²`
  (`RH.FreyStitch.spin_circle` at `m = 2`).

Then two inequalities fix `t`:
* `p + 1 − a = #ker(1 − π) ≤ d(1 − π) = p + 1 − t`, so `t ≤ a`;
* `(p + 1)² − a² = #ker(1 − π²) ≤ #ker(1 + π) · #ker(1 − π) ≤ (p + 1 + t)(p + 1 − a)`, so `a ≤ t`, as `p + 1 − a > 0`.

Hence `t = a` (`frobeniusTrace_eq_traceOfFrobenius`) and `#Fix(π) = d(1 − π)` (`card_fixed_eq_deg`). The
consequences: the Galois trace on `E[n]` is `a_p` (`galoisTrace_eq_traceOfFrobenius`), also for the Frey curve
(`freyAB_galoisTrace_eq_apOfModel'`), and Hasse holds for the fixed points of `π` (`hasse_fixed`).
-/

set_option autoImplicit false

noncomputable section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace RH.FrobeniusCount

/-! ## Kernels under composition -/

/-- **`#ker(f ∘ g) ≤ #ker f · #ker g`** for endomorphisms with finite kernels. -/
theorem card_ker_mul_le {A : Type*} [AddCommGroup A] (f g : AddMonoid.End A)
    [Finite (AddMonoidHom.ker f)] [Finite (AddMonoidHom.ker g)] :
    Nat.card (AddMonoidHom.ker (f * g)) ≤ Nat.card (AddMonoidHom.ker f) * Nat.card (AddMonoidHom.ker g) := by
  classical
  have hmem : ∀ x : AddMonoidHom.ker (f * g), g x.1 ∈ AddMonoidHom.ker f := fun x =>
    AddMonoidHom.mem_ker.2 (AddMonoidHom.mem_ker.1 x.2)
  let s : AddMonoidHom.ker f → A := fun y =>
    if h : ∃ x : AddMonoidHom.ker (f * g), g x.1 = y.1 then h.choose.1 else 0
  have hs : ∀ x : AddMonoidHom.ker (f * g), g (s ⟨g x.1, hmem x⟩) = g x.1 := by
    intro x
    have hex : ∃ x' : AddMonoidHom.ker (f * g), g x'.1 = (⟨g x.1, hmem x⟩ : AddMonoidHom.ker f).1 := ⟨x, rfl⟩
    change g (if h : ∃ x' : AddMonoidHom.ker (f * g), g x'.1 = (⟨g x.1, hmem x⟩ : AddMonoidHom.ker f).1
      then h.choose.1 else 0) = g x.1
    rw [dif_pos hex]
    exact hex.choose_spec
  have hmem2 : ∀ x : AddMonoidHom.ker (f * g), x.1 - s ⟨g x.1, hmem x⟩ ∈ AddMonoidHom.ker g := by
    intro x
    have h : g (x.1 - s ⟨g x.1, hmem x⟩) = 0 := by rw [map_sub, hs x, sub_self]
    exact AddMonoidHom.mem_ker.2 h
  let F : AddMonoidHom.ker (f * g) → AddMonoidHom.ker f × AddMonoidHom.ker g := fun x =>
    (⟨g x.1, hmem x⟩, ⟨x.1 - s ⟨g x.1, hmem x⟩, hmem2 x⟩)
  have hF : Function.Injective F := by
    intro x₁ x₂ h
    have h1 : g x₁.1 = g x₂.1 := congrArg (fun z => (z.1 : A)) h
    have h2 : x₁.1 - s ⟨g x₁.1, hmem x₁⟩ = x₂.1 - s ⟨g x₂.1, hmem x₂⟩ := congrArg (fun z => (z.2 : A)) h
    have e : s ⟨g x₁.1, hmem x₁⟩ = s ⟨g x₂.1, hmem x₂⟩ := congrArg s (Subtype.ext h1)
    rw [e] at h2
    exact Subtype.ext (sub_left_injective h2)
  calc Nat.card (AddMonoidHom.ker (f * g))
      ≤ Nat.card (AddMonoidHom.ker f × AddMonoidHom.ker g) := Nat.card_le_card_of_injective F hF
    _ = Nat.card (AddMonoidHom.ker f) * Nat.card (AddMonoidHom.ker g) := Nat.card_prod _ _

/-! ## The kernel bound -/

section KernelBound

open P2MW.S_WeierstrassCurve_Affine_Point_card_ker_eq_max_natDegree.M4cP4T3C
open P2MW.S_WeierstrassCurve_dualIsogenyExistence_rationalEndSubring.WeierstrassCurve.DualExist (XRep)

variable {k : Type*} [Field k]

/-- The coordinates of a point, `none` at infinity. -/
def ptPair {W : WeierstrassCurve k} : W.toAffine.Point → Option (k × k)
  | .zero => none
  | .some x y _ => some (x, y)

theorem ptPair_injective {W : WeierstrassCurve k} : Function.Injective (ptPair (W := W)) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [ptPair] at h
  · simp [ptPair] at h
  · simp only [ptPair, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- **The points whose `x`-coordinate lies in a finite set are finitely many.** -/
theorem finite_xc_mem {W : WeierstrassCurve k} {B : Set k} (hB : B.Finite) :
    {P : W.toAffine.Point | xc P ∈ B}.Finite := by
  have hY : ∀ x : k, {y : k | W.toAffine.Equation x y}.Finite := by
    intro x
    have hpoly : W.toAffine.polynomial.map (evalRingHom x) ≠ 0 :=
      (Affine.monic_polynomial.map (evalRingHom x)).ne_zero
    refine (Polynomial.finite_setOfPred_isRoot hpoly).subset fun y hy => ?_
    rw [Set.mem_ofPred_eq, IsRoot.def, map_evalRingHom_eval]
    exact hy
  have hT : {z : k × k | z.1 ∈ B ∧ W.toAffine.Equation z.1 z.2}.Finite := by
    refine (hB.biUnion fun x _ => (Set.finite_singleton x).prod (hY x)).subset ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact Set.mem_biUnion hx ⟨rfl, hy⟩
  refine Set.Finite.of_finite_image ?_ (fun P₁ _ P₂ _ h => ptPair_injective h)
  refine ((hT.image some).insert none).subset ?_
  rintro _ ⟨P, hP, rfl⟩
  rcases P with _ | ⟨x, y, h⟩
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨(x, y), ⟨hP, h.1⟩, rfl⟩

variable [DecidableEq k] [IsAlgClosed k]

/-- **The kernel bound**: an endomorphism whose `x`-coordinate is `u(x)/v(x)` off finitely many `x` (FLT's `XRep`,
`deg v < deg u`) has a finite kernel with at most `deg u` points. The fibre over a generic point `(a, b)` is in bijection
with the roots of `u − a v`, which has degree `deg u`. This is the proof of P2M's `card_ker_eq_max_natDegree` without its
separability hypothesis, which is used there only to make those roots distinct. -/
theorem card_ker_le_of_xRep (W : WeierstrassCurve k) [W.IsElliptic] (ψ : W.toAffine.Point →+ W.toAffine.Point)
    {u v : k[X]} (hr : XRep W ψ u v) : Finite ψ.ker ∧ Nat.card ψ.ker ≤ u.natDegree := by
  obtain ⟨huv, hvu, B, hB, hrep⟩ := hr
  have hΨ₂ : W.Ψ₂Sq ≠ 0 := Ψ₂Sq_ne_zero
  have hSfin : {P : W.toAffine.Point | xc P ∈ B}.Finite := finite_xc_mem hB
  have hnocommon : ∀ t : k, u.eval t = 0 → v.eval t = 0 → False := by
    intro t hg0 hh0
    obtain ⟨c, e, hce⟩ := huv
    have h1 := congrArg (Polynomial.eval t) hce
    simp only [eval_add, eval_mul, eval_one, hg0, hh0, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  have hu0 : u ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hvu; exact Nat.not_lt_zero _ hvu
  have hlead : u.coeff u.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hu0
  have hadeg : ∀ a : k, (u - C a * v).natDegree = u.natDegree := by
    intro a
    refine le_antisymm ((natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le a v).trans hvu.le)))
      (le_natDegree_of_ne_zero ?_)
    rwa [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt hvu, mul_zero, sub_zero]
  have hbadfin : (((↑(W.Ψ₂Sq.roots.toFinset) : Set k) ∪
      ((fun P : W.toAffine.Point => xc (ψ P)) '' {P : W.toAffine.Point | xc P ∈ B})) ∪
      ((fun x => u.eval x / v.eval x) '' B)).Finite :=
    ((Finset.finite_toSet _).union (hSfin.image _)).union (hB.image _)
  obtain ⟨a, ha⟩ := hbadfin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at ha
  obtain ⟨⟨ha₃, ha₄⟩, ha₅⟩ := ha
  have hpane : u - C a * v ≠ 0 := fun h0 => by
    have := hadeg a
    rw [h0, natDegree_zero] at this
    omega
  have hΨ₂a : W.Ψ₂Sq.eval a ≠ 0 := fun h0 =>
    ha₃ (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hΨ₂).mpr h0)))
  obtain ⟨b, hb⟩ := exists_equation (W := W) a
  have hbns : W.toAffine.Nonsingular a b := (equation_iff_nonsingular (W := W)).mp hb
  have hbne : b ≠ W.toAffine.negY a b := fun hbeq => hΨ₂a (by
    rw [← sq_sub_negY_eq_eval_Ψ₂Sq (W := W) hb, ← hbeq, sub_self, zero_pow two_ne_zero])
  set Q₀ : W.toAffine.Point := Point.some a b hbns with hQ₀
  have hQ₀ne : Q₀ ≠ 0 := Point.some_ne_zero hbns
  have hQ₀neg : Q₀ ≠ -Q₀ := by
    rw [hQ₀, Point.neg_some, ne_eq, Point.some.injEq, not_and]
    exact fun _ => hbne
  have hdichot : ∀ T : W.toAffine.Point, T ≠ 0 → xc T = a → T = Q₀ ∨ T = -Q₀ := by
    rintro (_ | ⟨xT, yT, hT⟩) hT0 hxT
    · exact absurd rfl hT0
    · rw [xc_some] at hxT
      subst hxT
      rcases Y_eq_of_X_eq hT.left hb rfl with hy | hy
      · left; rw [hQ₀, Point.some.injEq]; exact ⟨rfl, hy⟩
      · right; rw [hQ₀, Point.neg_some, Point.some.injEq]; exact ⟨rfl, hy⟩
  have hnotB : ∀ P : W.toAffine.Point, ψ P = Q₀ → xc P ∉ B := by
    intro P hPQ hPB
    exact ha₄ ⟨P, hPB, show xc (ψ P) = a by rw [hPQ, hQ₀, xc_some]⟩
  have hmem : ∀ P : W.toAffine.Point, ψ P = Q₀ → (u - C a * v).eval (xc P) = 0 := by
    intro P hPQ
    have hP0 : P ≠ 0 := fun h0 => hQ₀ne (by rw [← hPQ, h0, _root_.map_zero])
    have hPB := hnotB P hPQ
    rcases P with _ | ⟨xP, yP, hP⟩
    · exact absurd rfl hP0
    · rw [xc_some] at hPB ⊢
      obtain ⟨x', y', h', e, r⟩ := hrep xP yP hP hPB
      rw [hPQ, hQ₀] at e
      obtain ⟨hx', -⟩ := (Point.some.injEq ..).mp e
      rw [eval_sub, eval_mul, eval_C, ← r, ← hx', sub_self]
  have hbij : Function.Bijective (fun P : {P : W.toAffine.Point // ψ P = Q₀} =>
      (⟨xc P.1, hmem P.1 P.2⟩ : {x : k // (u - C a * v).eval x = 0})) := by
    constructor
    · rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ h12
      simp only [Subtype.mk.injEq] at h12
      have hP₁0 : P₁ ≠ 0 := fun h0 => hQ₀ne (by rw [← hP₁, h0, _root_.map_zero])
      have hP₂0 : P₂ ≠ 0 := fun h0 => hQ₀ne (by rw [← hP₂, h0, _root_.map_zero])
      rcases P₁ with _ | ⟨x₁, y₁, h₁⟩
      · exact absurd rfl hP₁0
      rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
      · exact absurd rfl hP₂0
      rw [xc_some, xc_some] at h12
      subst h12
      rcases Y_eq_of_X_eq h₂.left h₁.left rfl with hy | hy
      · refine Subtype.ext ?_
        rw [Point.some.injEq]
        exact ⟨rfl, hy.symm⟩
      · exfalso
        have h21 : (Point.some x₁ y₂ h₂ : W.toAffine.Point) = -(Point.some x₁ y₁ h₁) := by
          rw [Point.neg_some, Point.some.injEq]
          exact ⟨rfl, hy⟩
        apply hQ₀neg
        calc Q₀ = ψ (Point.some x₁ y₂ h₂) := hP₂.symm
          _ = ψ (-(Point.some x₁ y₁ h₁)) := by rw [h21]
          _ = -ψ (Point.some x₁ y₁ h₁) := _root_.map_neg ψ _
          _ = -Q₀ := by rw [hP₁]
    · rintro ⟨x₀, hx₀⟩
      have hgx₀ : u.eval x₀ = a * v.eval x₀ := by
        have h1 := hx₀
        rw [eval_sub, eval_mul, eval_C, sub_eq_zero] at h1
        exact h1
      have hhx₀ : v.eval x₀ ≠ 0 := fun hh0 => hnocommon x₀ (by rw [hgx₀, hh0, mul_zero]) hh0
      obtain ⟨y₀, hy₀⟩ := exists_equation (W := W) x₀
      have hns₀ : W.toAffine.Nonsingular x₀ y₀ := (equation_iff_nonsingular (W := W)).mp hy₀
      have hx₀B : x₀ ∉ B := fun hmemB => ha₅ ⟨x₀, hmemB, (div_eq_iff hhx₀).mpr hgx₀⟩
      obtain ⟨x', y', h', e, r⟩ := hrep x₀ y₀ hns₀ hx₀B
      have hψ₀ : ψ (Point.some x₀ y₀ hns₀) ≠ 0 := by
        rw [e]
        exact Point.some_ne_zero h'
      have hxa₀ : xc (ψ (Point.some x₀ y₀ hns₀)) = a := by
        rw [e, xc_some]
        exact mul_right_cancel₀ hhx₀ (by rw [r, hgx₀])
      rcases hdichot _ hψ₀ hxa₀ with hQ | hQ
      · exact ⟨⟨_, hQ⟩, Subtype.ext (xc_some hns₀)⟩
      · refine ⟨⟨-(Point.some x₀ y₀ hns₀), ?_⟩, ?_⟩
        · rw [_root_.map_neg, hQ, neg_neg]
        · refine Subtype.ext ?_
          show xc (-(Point.some x₀ y₀ hns₀)) = x₀
          rw [Point.neg_some, xc_some]
  have hdpos : 0 < (u - C a * v).natDegree := by
    rw [hadeg a]
    omega
  obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root (u - C a * v) (natDegree_pos_iff_degree_pos.mp hdpos).ne'
  obtain ⟨P₀, -⟩ := hbij.2 ⟨x₀, hx₀⟩
  have e1 : ψ.ker ≃ {x : k // (u - C a * v).eval x = 0} :=
    (fiberEquivKer ψ P₀.2).symm.trans (Equiv.ofBijective _ hbij)
  have hfin : Finite {x : k // (u - C a * v).eval x = 0} := (Polynomial.finite_setOfPred_isRoot hpane).to_subtype
  refine ⟨Finite.of_equiv _ e1.symm, ?_⟩
  calc Nat.card ψ.ker = Nat.card {x : k // (u - C a * v).eval x = 0} := Nat.card_congr e1
    _ = Nat.card ((u - C a * v).roots.toFinset : Finset k) :=
        Nat.card_congr ((Equiv.refl k).subtypeEquiv fun x => by
          rw [Multiset.mem_toFinset, mem_roots hpane, IsRoot]
          exact Iff.rfl)
    _ = ((u - C a * v).roots.toFinset).card := Nat.card_eq_finsetCard _
    _ ≤ Multiset.card (u - C a * v).roots := Multiset.toFinset_card_le _
    _ ≤ (u - C a * v).natDegree := card_roots' _
    _ = u.natDegree := hadeg a

end KernelBound

/-! ## The points fixed by `π²` -/

section Square

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [DecidableEq k] [Algebra (ZMod p) k] [IsAlgClosed k]
  (W : WeierstrassCurve (ZMod p))

local notation "σp" => FiniteField.frobeniusAlgHom (ZMod p) k

omit [IsAlgClosed k] in
theorem frobeniusPoint_apply (P : (W⁄k).Point) :
    WeilPos.frobeniusPoint k W P = Point.map (W' := W) (FiniteField.frobeniusAlgHom (ZMod p) k) P := rfl

/-- **The points fixed by `π²` are the points over a field with `p²` elements.** Embed the field `E` in `k`. Its image
is the set of roots of `X^{p²} − X`, as it has `p²` elements and the polynomial has at most `p²` roots. A point of
`W(k)` is fixed by `π²` exactly when its coordinates are such roots. -/
theorem natCard_fixed_frobeniusPoint_sq (E : Type) [Field E] [Finite E] [Algebra (ZMod p) E] [DecidableEq E]
    (hE : Nat.card E = p ^ 2) :
    Nat.card {P : (W⁄k).Point // WeilPos.frobeniusPoint k W (WeilPos.frobeniusPoint k W P) = P} =
      Nat.card (W⁄E).Point := by
  classical
  have := Fintype.ofFinite E
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  let ι : E →ₐ[ZMod p] k := IsAlgClosed.lift
  have hι : Function.Injective ι := ι.toRingHom.injective
  have hσx : ∀ x : k, σp (σp x) = (x ^ p) ^ p := by
    intro x
    simp only [FiniteField.coe_frobeniusAlgHom, ZMod.card]
  have hE2 : ∀ e : E, (e ^ p) ^ p = e := by
    intro e
    rw [← pow_mul, ← sq, ← hE, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card e
  have hrange : ∀ z : k, (z ^ p) ^ p = z → ∃ e : E, ι e = z := by
    intro z hz
    have hQ0 : (X ^ p ^ 2 - X : k[X]) ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero k two_ne_zero hp1
    have hdeg : (X ^ p ^ 2 - X : k[X]).natDegree = p ^ 2 :=
      FiniteField.X_pow_card_pow_sub_X_natDegree_eq k two_ne_zero hp1
    have hroot : ∀ w : k, (w ^ p) ^ p = w → w ∈ (X ^ p ^ 2 - X : k[X]).roots.toFinset := by
      intro w hw
      rw [Multiset.mem_toFinset, mem_roots hQ0, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero, sq, pow_mul, hw]
    have hsub : Finset.univ.image ι ⊆ (X ^ p ^ 2 - X : k[X]).roots.toFinset := by
      intro w hw
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hw
      exact hroot _ (by rw [← map_pow, ← map_pow, hE2])
    have hcard : (X ^ p ^ 2 - X : k[X]).roots.toFinset.card ≤ (Finset.univ.image ι).card := by
      rw [Finset.card_image_of_injective _ hι, Finset.card_univ, ← Nat.card_eq_fintype_card, hE]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg.le)
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    have hzmem := hroot z hz
    rw [← heq] at hzmem
    obtain ⟨e, -, he⟩ := Finset.mem_image.mp hzmem
    exact ⟨e, he⟩
  have hcomp : ((σp).comp σp).comp ι = ι := by
    ext e
    change σp (σp (ι e)) = ι e
    rw [hσx, ← map_pow, ← map_pow, hE2]
  have hfix : ∀ Q : (W⁄E).Point,
      WeilPos.frobeniusPoint k W (WeilPos.frobeniusPoint k W (Point.map ι Q)) = Point.map ι Q := by
    intro Q
    rw [frobeniusPoint_apply, frobeniusPoint_apply, Point.map_map, Point.map_map, hcomp]
  let g : (W⁄E).Point →
      {P : (W⁄k).Point // WeilPos.frobeniusPoint k W (WeilPos.frobeniusPoint k W P) = P} :=
    fun Q => ⟨Point.map ι Q, hfix Q⟩
  have hg : Function.Bijective g := by
    refine ⟨fun Q₁ Q₂ h => Point.map_injective ι (congrArg Subtype.val h), ?_⟩
    rintro ⟨P, hP⟩
    cases P with
    | zero => exact ⟨0, rfl⟩
    | some x y h =>
      rw [frobeniusPoint_apply, frobeniusPoint_apply, Point.map_some, Point.map_some, Point.some.injEq] at hP
      obtain ⟨hx, hy⟩ := hP
      rw [hσx] at hx hy
      obtain ⟨a, rfl⟩ := hrange x hx
      obtain ⟨b, rfl⟩ := hrange y hy
      have h' : (W⁄E).Nonsingular a b := (W.toAffine.baseChange_nonsingular (f := ι) hι a b).mp h
      refine ⟨.some a b h', Subtype.ext ?_⟩
      change Point.map ι (.some a b h') = _
      rw [Point.map_some]
  exact (Nat.card_congr (Equiv.ofBijective g hg)).symm

end Square

/-! ## The trace of Frobenius is the point count -/

section Trace

open P2MW.S_WeierstrassCurve_dualIsogenyExistence_rationalEndSubring.WeierstrassCurve.DualExist
  (d d_para d_one d_zero deg_eq exists_xRep)

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [DecidableEq k] [Algebra (ZMod p) k] [IsAlgClosed k]
  [Algebra.IsAlgebraic (ZMod p) k] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]

local notation "Fπ" => WeilPos.frobeniusPoint k W

/-- **The degree trace of Frobenius is the point-count trace**: `t = d(1 + π) − 1 − p` equals
`a = p + 1 − #W(𝔽_p)`, with no hypothesis. -/
theorem frobeniusTrace_eq_traceOfFrobenius : WeilPos.frobeniusTrace k W = W.traceOfFrobenius := by
  classical
  have : (W.baseChange k).IsElliptic := inferInstanceAs ((W.map (algebraMap (ZMod p) k)).IsElliptic)
  have hπS : Fπ ∈ rationalEndSubring k W := WeilPos.frobeniusPoint_mem_rationalEndSubring k W
  have h1S : (1 : AddMonoid.End (W⁄k).Point) ∈ rationalEndSubring k W := one_mem _
  have hplus : d k W (1 + Fπ) = 1 + WeilPos.frobeniusTrace k W + p := by
    rw [WeilPos.frobeniusTrace, ZMod.card]
    ring
  have hpara := d_para k W 1 Fπ h1S hπS
  rw [d_one, WeilPos.d_frobeniusPoint, ZMod.card] at hpara
  have hminus : d k W (1 - Fπ) = p + 1 - WeilPos.frobeniusTrace k W := by linarith
  have ht2 : WeilPos.frobeniusTrace k W ^ 2 ≤ 4 * (p : ℤ) := by
    have := WeilPos.frobeniusTrace_sq_le k W
    rwa [ZMod.card] at this
  have ha2 : W.traceOfFrobenius ^ 2 ≤ 4 * (p : ℤ) := by
    have := RH.FreyStitch.hasse_bound W
    rwa [Nat.card_zmod] at this
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hne_minus : (1 - Fπ) ≠ 0 := by
    intro h0
    rw [h0, d_zero] at hminus
    nlinarith
  have hne_plus : (1 + Fπ) ≠ 0 := by
    intro h0
    rw [h0, d_zero] at hplus
    nlinarith
  obtain ⟨u₁, v₁, hr₁⟩ := exists_xRep k W (sub_mem h1S hπS) hne_minus
  obtain ⟨u₂, v₂, hr₂⟩ := exists_xRep k W (add_mem h1S hπS) hne_plus
  obtain ⟨hfin₁, hb₁⟩ := card_ker_le_of_xRep (W.baseChange k) (1 - Fπ : AddMonoid.End (W⁄k).Point) hr₁
  obtain ⟨hfin₂, hb₂⟩ := card_ker_le_of_xRep (W.baseChange k) (1 + Fπ : AddMonoid.End (W⁄k).Point) hr₂
  have hd₁ : (u₁.natDegree : ℤ) = p + 1 - WeilPos.frobeniusTrace k W := by
    rw [← deg_eq hr₁]
    exact hminus
  have hd₂ : (u₂.natDegree : ℤ) = 1 + WeilPos.frobeniusTrace k W + p := by
    rw [← deg_eq hr₂]
    exact hplus
  -- `ker(1 − π)` is `W(𝔽_p)`
  have hK₁ : Nat.card (AddMonoidHom.ker (1 - Fπ)) = W.card := by
    rw [← RH.FreyStitch.natCard_fixed_frobeniusPoint (k := k) W]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun P => by
      rw [AddMonoidHom.mem_ker]
      change P - Fπ P = 0 ↔ Fπ P = P
      rw [sub_eq_zero, eq_comm])
  -- `ker(1 − π²)` is `W(𝔽_{p²})`
  have : Finite (FiniteField.Extension (ZMod p) p 2) :=
    Nat.finite_of_card_ne_zero (by
      rw [FiniteField.natCard_extension, Nat.card_zmod]
      exact pow_ne_zero 2 (Fact.out : p.Prime).ne_zero)
  have hK₂ : Nat.card (AddMonoidHom.ker (1 - Fπ * Fπ)) =
      Nat.card (W⁄(FiniteField.Extension (ZMod p) p 2)).Point := by
    rw [← natCard_fixed_frobeniusPoint_sq (k := k) W (FiniteField.Extension (ZMod p) p 2)
      (by rw [FiniteField.natCard_extension, Nat.card_zmod])]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun P => by
      rw [AddMonoidHom.mem_ker]
      change P - Fπ (Fπ P) = 0 ↔ Fπ (Fπ P) = P
      rw [sub_eq_zero, eq_comm])
  obtain ⟨α, -, hs, hp, hm⟩ := RH.FreyStitch.spin_circle (p := p) W
  have h2 := hm 2
  rw [Nat.card_zmod] at hp h2
  have hN : (Nat.card (W⁄(FiniteField.Extension (ZMod p) p 2)).Point : ℂ) =
      (p : ℂ) ^ 2 + 1 - (α ^ 2 + starRingEnd ℂ α ^ 2) := by
    convert h2 <;> first | rfl | exact Subsingleton.elim _ _
  have hC : (Nat.card (AddMonoidHom.ker (1 - Fπ * Fπ)) : ℤ) = ((p : ℤ) + 1) ^ 2 - W.traceOfFrobenius ^ 2 := by
    have hC' : ((Nat.card (AddMonoidHom.ker (1 - Fπ * Fπ)) : ℤ) : ℂ) =
        ((((p : ℤ) + 1) ^ 2 - W.traceOfFrobenius ^ 2 : ℤ) : ℂ) := by
      rw [hK₂]
      push_cast
      rw [hN]
      have e : α ^ 2 + starRingEnd ℂ α ^ 2 = (α + starRingEnd ℂ α) ^ 2 - 2 * (α * starRingEnd ℂ α) := by ring
      rw [e, hs, hp]
      ring
    exact_mod_cast hC'
  -- `1 − π² = (1 + π)(1 − π)`
  have hfac : (1 + Fπ) * (1 - Fπ) = 1 - Fπ * Fπ := by
    rw [add_mul, one_mul, mul_sub, mul_one]
    abel
  have hKK := card_ker_mul_le (1 + Fπ) (1 - Fπ)
  rw [hfac] at hKK
  have hA : (Nat.card (AddMonoidHom.ker (1 - Fπ)) : ℤ) = p + 1 - W.traceOfFrobenius := by
    rw [hK₁, WeierstrassCurve.traceOfFrobenius, Nat.card_zmod]
    ring
  have hb₁' : (Nat.card (AddMonoidHom.ker (1 - Fπ)) : ℤ) ≤ p + 1 - WeilPos.frobeniusTrace k W := by
    rw [← hd₁]
    exact_mod_cast hb₁
  have hb₂' : (Nat.card (AddMonoidHom.ker (1 + Fπ)) : ℤ) ≤ 1 + WeilPos.frobeniusTrace k W + p := by
    rw [← hd₂]
    exact_mod_cast hb₂
  have hKK' : (Nat.card (AddMonoidHom.ker (1 - Fπ * Fπ)) : ℤ) ≤
      (Nat.card (AddMonoidHom.ker (1 + Fπ)) : ℤ) * (Nat.card (AddMonoidHom.ker (1 - Fπ)) : ℤ) := by
    exact_mod_cast hKK
  have hApos : 0 < (p : ℤ) + 1 - W.traceOfFrobenius := by nlinarith
  have hle1 : WeilPos.frobeniusTrace k W ≤ W.traceOfFrobenius := by linarith
  have hle2 : W.traceOfFrobenius ≤ WeilPos.frobeniusTrace k W := by
    have h3 : (Nat.card (AddMonoidHom.ker (1 + Fπ)) : ℤ) * (Nat.card (AddMonoidHom.ker (1 - Fπ)) : ℤ) ≤
        (1 + WeilPos.frobeniusTrace k W + p) * (Nat.card (AddMonoidHom.ker (1 - Fπ)) : ℤ) :=
      mul_le_mul_of_nonneg_right hb₂' (by positivity)
    rw [hA] at h3
    rw [hC, hA] at hKK'
    have h4 := le_trans hKK' h3
    have h5 : ((p : ℤ) + 1 - W.traceOfFrobenius) * (W.traceOfFrobenius - WeilPos.frobeniusTrace k W) ≤ 0 := by
      nlinarith [h4]
    by_contra hlt
    have h6 := mul_pos hApos (sub_pos.mpr (lt_of_not_ge hlt))
    linarith
  exact le_antisymm hle1 hle2

/-- **`#Fix(π) = d(1 − π)`**: the input of `RH.FreyStitch.frobeniusTrace_eq_traceOfFrobenius`, now proved. -/
theorem card_fixed_eq_deg :
    (Nat.card {P : (W⁄k).Point // Fπ P = P} : ℤ) = d k W (1 - Fπ) := by
  have ht := frobeniusTrace_eq_traceOfFrobenius (k := k) W
  have hpara := d_para k W 1 Fπ (one_mem _) (WeilPos.frobeniusPoint_mem_rationalEndSubring k W)
  rw [d_one, WeilPos.d_frobeniusPoint, ZMod.card] at hpara
  rw [RH.FreyStitch.natCard_fixed_frobeniusPoint (k := k) W]
  rw [WeilPos.frobeniusTrace, WeierstrassCurve.traceOfFrobenius, Nat.card_zmod, ZMod.card] at ht
  linarith

/-- **The trace of the Galois Frobenius on `E[n]` is `a_p`**, wherever it has a cyclic vector, with no input. -/
theorem galoisTrace_eq_traceOfFrobenius {n : ℕ} (hn : (n : k) ≠ 0) (v : Submodule.torsionBy ℤ (W⁄k).Point n)
    (hv : LinearIndependent (ZMod n)
      ![v, Point.galoisRepModuleEnd (ZMod p) W n (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) v]) :
    Point.galoisTrace (ZMod p) W n (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) =
      ((W.traceOfFrobenius : ℤ) : ZMod n) := by
  rw [(RH.FreyStitch.trace_det_frobenius_torsion W hn v hv).1, frobeniusTrace_eq_traceOfFrobenius]

/-- **Hasse for the fixed points of `π`**: `|#Fix(π) − p − 1| ≤ 2√p`, through FLT's degree positivity. -/
theorem hasse_fixed :
    |((Nat.card {P : (W⁄k).Point // Fπ P = P} : ℤ) : ℝ) - Fintype.card (ZMod p) - 1| ≤
      2 * Real.sqrt (Fintype.card (ZMod p)) :=
  WeilPos.hasse_of_card_fix_eq_deg k W (card_fixed_eq_deg W)

end Trace

section Frey

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [DecidableEq k] [Algebra (ZMod p) k] [IsAlgClosed k]
  [Algebra.IsAlgebraic (ZMod p) k] (A B : ℤ) [(RH.FreyStitch.freyAB (A : ZMod p) (B : ZMod p)).IsElliptic]

/-- **`tr(Frob_p | E_{A,B}[n]) = a_p(E_{A,B})` in `ℤ/n`**, wherever Frobenius has a cyclic vector, with no input. -/
theorem freyAB_galoisTrace_eq_apOfModel' {n : ℕ} (hn : (n : k) ≠ 0)
    (v : Submodule.torsionBy ℤ ((RH.FreyStitch.freyAB (A : ZMod p) (B : ZMod p))⁄k).Point n)
    (hv : LinearIndependent (ZMod n) ![v, Point.galoisRepModuleEnd (ZMod p)
      (RH.FreyStitch.freyAB (A : ZMod p) (B : ZMod p)) n (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) v]) :
    Point.galoisTrace (ZMod p) (RH.FreyStitch.freyAB (A : ZMod p) (B : ZMod p)) n
        (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) =
      (((RH.FreyStitch.freyAB A B).apOfModel p : ℤ) : ZMod n) :=
  RH.FreyStitch.freyAB_galoisTrace_eq_apOfModel A B (card_fixed_eq_deg (k := k) _) hn v hv

end Frey

end RH.FrobeniusCount
