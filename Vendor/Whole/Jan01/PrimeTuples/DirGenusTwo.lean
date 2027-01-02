import Vendor.Whole.Jan01.PrimeTuples.DirCover
import Vendor.Whole.Jan01.PrimeTuples.DirInfinity
import Vendor.Whole.Jan01.PrimeTuples.DirMonodromy
import Vendor.Whole.Jan01.PrimeTuples.DirGenus
import Vendor.Whole.Jan01.PrimeTuples.DirLift
import Vendor.Whole.Jan01.PrimeTuples.LineCover
import Vendor.Whole.Jan01.PrimeTuples.GenusBound
import Vendor.FLT.Theorems.Thm_AlgebraicCurve_Place_min_ord_le_ord_add
import Vendor.FLT.Theorems.Thm_AlgebraicCurve_Place_ord_add_eq_of_lt
import Vendor.FLT.Theorems.Thm_AlgebraicCurve_Place_ord_algebraMap
import Vendor.FLT.Theorems.Thm_AlgebraicCurve_RationalFunctionField_placeOfPoint_ne_placeInfty

/-!
# The genus of the cover along a direction `v` in characteristic `2`: `2 g(M) ≤ 2 m² n² [M : K(t)]`

Tom, 2027-01-01: "we should have it in characteristic 2 and the integers". Part C2b of
`dag/plans/2027-01-01_prime_tuples_small_characteristic.md`.

For a finite field `k`, `K = k̄`, distinct monic `gᵢ ∈ k[X]` of degree `n ≥ 2`, `v ∈ k[X]` separable of degree `n − 1` and coprime
to every `gᵢ`, and `M` the splitting field of `∏ᵢ (gᵢ(X) + t·v(X))` over `K(t)` (`dirCover`), under the Morse conditions `hmorse`,
`hone`: `2 g(M) ≤ 2 m² n² [M : K(t)]` (`RH.PrimeTuples.dir_genus_le_two`, stated for `char k = 2`, where `DirGenus.dir_genus_le`
does not apply: an inertia group of order `2` is wild and tame Riemann–Hurwitz fails).

Proof: the divisor of one differential, `dt`, with the different at each place bounded by hand, in every characteristic.
* `2g − 2 = deg (dt) = Σ_W ord_W(dt/dπ_W)` (the Riemann–Roch package of `LineCover`, `deg W = 1`).
* **Local parameters.** `ord_W f = 1 ⇒ ord_W(df/dπ_W) = 0` (FLT's `ord_differentialCoeff_D_of_ord_eq`, `n = 1`, from the
  regularity of units: no tameness). So `ord_W(dt) = 0` at an unramified `W` over `t = c` (`t − c` is a parameter), and
  `ord_W(dt) = −2` over `∞`, where `W` is unramified (`DirInfinity.dir_stabilizer_infty`) and `1/t` is a parameter,
  `dt = −t² d(1/t)`. The fibre over `∞` has `N = [M : K(t)]` places.
* **The wild places** (`DirGenusTwo.wild_bound`). At `W` over `c₀` with `e_W ≠ 1`, a nontrivial `τ` of the stabilizer moves a root
  `ρ` of block `i` to a root with the same residue `β`, so `β` is a root of `H = gᵢ + c₀v` of multiplicity `≥ 2`. With
  `ord_W P(ρ) = mult_β(P) · ord_W(ρ − β)` for every `P ∈ K[X]` (`DirGenusTwo.ord_aeval_eq`: the factors `ρ − γ`, `γ ≠ β`, are
  units) and `H(ρ) = −(t − c₀) v(ρ)`: `mult_β(H) · ord_W(ρ − β) = e_W ≤ 2` (`DirGenus.card_stabilizer_le_two`), so `ρ − β` is a
  local parameter. The chain rule on `gᵢ(ρ) + t v(ρ) = 0` gives `v(ρ)² dt = −Wᵢ(ρ) dρ`, `Wᵢ = gᵢ'v − gᵢv' ≠ 0`
  (`DirLift.W_ne_zero`, every characteristic), so `ord_W(dt/dπ_W) = ord_W Wᵢ(ρ) = mult_β(Wᵢ) ≤ 2n − 2 ≤ (n − 1) e_W`.
* **The count.** The ramified places lie over the `≤ m(2n − 2)` points of `dirBadSet`; over each, `Σ_W ord_W(dt) ≤ (n − 1) Σ e_W = (n − 1) N`.
  So `2g − 2 ≤ −2N + m(2n − 2)(n − 1) N`, and `2g ≤ 2 m² n² N`.

No step uses the characteristic: the hypothesis `ringChar k = 2` is in the statement for the assembly in characteristic `2`, and
the bound holds as proved in every characteristic.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeTuples

open Polynomial

variable {k : Type} [Field k] [Fintype k]

namespace DirGenusTwo

open AlgebraicCurve

/-! ### Orders at a place -/

section PlaceOrd

variable {K M : Type*} [Field K] [Field M] [Algebra K M] (W : Place K M)

/-- An element of `O_W` with nonzero residue has order `0`. -/
theorem ord_eq_zero_of_residue_ne_zero {y : M} (hy : y ∈ W.toValuationSubring)
    (h : IsLocalRing.residue W.toValuationSubring ⟨y, hy⟩ ≠ 0) : W.ord y = 0 := by
  have hu : IsUnit (⟨y, hy⟩ : W.toValuationSubring) := by
    by_contra hnu
    exact h ((IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
  have h0 := W.ord_coe_unit hu.unit
  rwa [IsUnit.unit_spec] at h0

/-- A nonzero element of `O_W` with residue `0` has positive order. -/
theorem ord_pos_of_residue_eq_zero {y : M} (hy : y ∈ W.toValuationSubring) (hy0 : y ≠ 0)
    (h : IsLocalRing.residue W.toValuationSubring ⟨y, hy⟩ = 0) : 0 < W.ord y :=
  (Place.mem_maximalIdeal_iff_ord_pos W hy0 hy).mp ((IsLocalRing.residue_eq_zero_iff _).mp h)

/-- The order of a product of nonzero elements is the sum of the orders. -/
theorem ord_multiset_prod (s : Multiset M) (hs : ∀ y ∈ s, y ≠ 0) :
    W.ord s.prod = (s.map W.ord).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [W.ord_one]
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ y ∈ s, y ≠ 0 := fun y hy => hs y (Multiset.mem_cons_of_mem hy)
    have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero fun h0 => hs' 0 h0 rfl
    rw [Multiset.prod_cons, W.ord_mul ha hprod, ih hs', Multiset.map_cons, Multiset.sum_cons]

omit [Field K] [Field M] [Algebra K M] in
open Classical in
theorem sum_map_ite_eq (s : Multiset K) (β : K) (o : ℤ) :
    (s.map fun a => if a = β then o else 0).sum = (s.count β : ℤ) * o := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : a = β
    · subst h
      simp only [if_true]
      push_cast
      ring
    · rw [if_neg h, if_neg (Ne.symm h)]
      simp

open Classical in
/-- **The order of `P(ρ)` is `mult_β(P) · ord_W(ρ − β)`**, for `K` algebraically closed, `ρ ∉ K` with `ord_W(ρ − β) > 0`:
the factors `ρ − γ`, `γ ≠ β`, are units. -/
theorem ord_aeval_eq [IsAlgClosed K] {ρ : M} {β : K} (hpos : 0 < W.ord (ρ - algebraMap K M β))
    (hK : ∀ γ : K, ρ - algebraMap K M γ ≠ 0) {P : K[X]} (hP : P ≠ 0) :
    aeval ρ P ≠ 0 ∧ W.ord (aeval ρ P) = (P.rootMultiplicity β : ℤ) * W.ord (ρ - algebraMap K M β) := by
  have hsplit : C P.leadingCoeff * (P.roots.map fun a => X - C a).prod = P :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree)
  have heval : aeval ρ P = algebraMap K M P.leadingCoeff *
      (P.roots.map fun a => ρ - algebraMap K M a).prod := by
    conv_lhs => rw [← hsplit]
    rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  have hlc : algebraMap K M P.leadingCoeff ≠ 0 :=
    (_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hP)
  have hfac : ∀ y ∈ P.roots.map (fun a => ρ - algebraMap K M a), y ≠ 0 := by
    intro y hy
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hy
    exact hK a
  have hprod : (P.roots.map fun a => ρ - algebraMap K M a).prod ≠ 0 :=
    Multiset.prod_ne_zero fun h0 => hfac 0 h0 rfl
  refine ⟨by rw [heval]; exact mul_ne_zero hlc hprod, ?_⟩
  have hone : ∀ γ : K, W.ord (ρ - algebraMap K M γ) =
      if γ = β then W.ord (ρ - algebraMap K M β) else 0 := by
    intro γ
    split_ifs with h
    · rw [h]
    · have hc : algebraMap K M (β - γ) ≠ 0 := (_root_.map_ne_zero _).mpr (sub_ne_zero.mpr (Ne.symm h))
      have e : ρ - algebraMap K M γ = algebraMap K M (β - γ) + (ρ - algebraMap K M β) := by
        rw [map_sub]
        ring
      rw [e, W.ord_add_eq_of_lt hc (hK β) (by rw [W.ord_algebraMap]; exact hpos), W.ord_algebraMap]
  rw [heval, W.ord_mul hlc hprod, W.ord_algebraMap, zero_add, ord_multiset_prod W _ hfac,
    Multiset.map_map]
  have e2 : (W.ord ∘ fun a => ρ - algebraMap K M a) =
      fun a => if a = β then W.ord (ρ - algebraMap K M β) else 0 := by
    funext a
    exact hone a
  rw [e2, sum_map_ite_eq, count_roots]

end PlaceOrd

/-! ### Orders over the line: `t − c` and `t` -/

section LineOrd

variable {K M : Type*} [Field K] [Field M] [Algebra K M] [Algebra (RatFunc K) M] [IsScalarTower K (RatFunc K) M]
  [Algebra.IsIntegral (RatFunc K) M] (W : Place K M)

/-- Over `t = c`, `ord_W(t − c) = e_W`. -/
theorem ord_X_sub_of_restrict_eq (c : K)
    (hW : W.restrict (RatFunc K) = RationalFunctionField.placeOfPoint K c) :
    W.ord (algebraMap (RatFunc K) M RatFunc.X - algebraMap K M c) = W.ramificationIndex (RatFunc K) := by
  have hyx : algebraMap (RatFunc K) M (algebraMap K[X] (RatFunc K) (X - C c)) =
      algebraMap (RatFunc K) M RatFunc.X - algebraMap K M c := by
    rw [map_sub, RatFunc.algebraMap_X, map_sub, IsScalarTower.algebraMap_apply K (RatFunc K) M c]
    congr 2
  rw [← hyx, W.ord_restrict, hW, RationalFunctionField.ord_placeOfPoint_algebraMap c (X_sub_C_ne_zero c),
    rootMultiplicity_X_sub_C_self]
  push_cast
  ring

/-- Over `∞`, `ord_W t = −e_W`. -/
theorem ord_X_of_restrict_infty [DecidableEq (RatFunc K)]
    (hW : W.restrict (RatFunc K) = RationalFunctionField.placeInfty K) :
    W.ord (algebraMap (RatFunc K) M RatFunc.X) = -(W.ramificationIndex (RatFunc K) : ℤ) := by
  rw [W.ord_restrict, hW, RationalFunctionField.ord_placeInfty_X]
  ring

end LineOrd

/-! ### Differentials at a place, in every characteristic -/

section Diff

variable {K M : Type*} [Field K] [Field M] [Algebra K M] (W : Place K M) [W.DCoordGenerates]
  [Nontrivial Ω[M⁄K]]

theorem differentialCoeff_add (ω₁ ω₂ : Ω[M⁄K]) :
    W.differentialCoeff (ω₁ + ω₂) = W.differentialCoeff ω₁ + W.differentialCoeff ω₂ :=
  W.differentialCoeff_unique (by rw [add_smul, W.differentialCoeff_smul_dCoord, W.differentialCoeff_smul_dCoord])

/-- **A local parameter has a unit differential**: `ord_W f = 1 ⇒ df/dπ_W` is a nonzero unit, in every characteristic (FLT's
`ord_differentialCoeff_D_of_ord_eq` with `n = 1`, from the local regularity of units). -/
theorem differentialCoeff_D_of_ord_eq_one
    (hreg : ∀ (w : Place K M) (u : M), u ≠ 0 → w.ord u = 0 →
      w.differentialCoeff (KaehlerDifferential.D K M u) = 0 ∨
        0 ≤ w.ord (w.differentialCoeff (KaehlerDifferential.D K M u)))
    {f : M} (hf : W.ord f = 1) :
    W.differentialCoeff (KaehlerDifferential.D K M f) ≠ 0 ∧
      W.ord (W.differentialCoeff (KaehlerDifferential.D K M f)) = 0 := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [W.ord_zero] at hf
    exact zero_ne_one hf
  have h := P2MW.S_AlgebraicCurve_map_ne_zero_of_tame.AlgebraicCurve.ord_differentialCoeff_D_of_ord_eq W hreg hf0
    (n := 1) (by rw [Nat.cast_one]; exact one_ne_zero) (by rw [hf]; rfl)
  refine ⟨h.1, ?_⟩
  rw [h.2]
  simp

/-- **A simple pole has a differential of order `−2`**: `ord_W t = −1 ⇒ ord_W(dt/dπ_W) = −2` (`dt = −t² d(1/t)`). -/
theorem differentialCoeff_D_of_ord_eq_neg_one
    (hreg : ∀ (w : Place K M) (u : M), u ≠ 0 → w.ord u = 0 →
      w.differentialCoeff (KaehlerDifferential.D K M u) = 0 ∨
        0 ≤ w.ord (w.differentialCoeff (KaehlerDifferential.D K M u)))
    {t : M} (ht : W.ord t = -1) :
    W.differentialCoeff (KaehlerDifferential.D K M t) ≠ 0 ∧
      W.ord (W.differentialCoeff (KaehlerDifferential.D K M t)) = -2 := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [W.ord_zero] at ht
    norm_num at ht
  have hinv : W.ord t⁻¹ = 1 := by rw [W.ord_inv, ht]; rfl
  have h1 := differentialCoeff_D_of_ord_eq_one W hreg hinv
  have hl := (KaehlerDifferential.D K M).leibniz t t⁻¹
  rw [mul_inv_cancel₀ ht0, Derivation.map_one_eq_zero] at hl
  have key : KaehlerDifferential.D K M t = (-t * t) • KaehlerDifferential.D K M t⁻¹ := by
    have e1 : KaehlerDifferential.D K M t = t • (t⁻¹ • KaehlerDifferential.D K M t) := by
      rw [smul_smul, mul_inv_cancel₀ ht0, one_smul]
    have e2 : t⁻¹ • KaehlerDifferential.D K M t = -(t • KaehlerDifferential.D K M t⁻¹) :=
      eq_neg_of_add_eq_zero_right hl.symm
    rw [e1, e2, smul_neg, smul_smul, ← neg_smul, neg_mul]
  rw [key, W.differentialCoeff_smul]
  have hnt : -t * t ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ht0) ht0
  refine ⟨mul_ne_zero hnt h1.1, ?_⟩
  rw [W.ord_mul hnt h1.1, W.ord_mul (neg_ne_zero.mpr ht0) ht0, Place.ord_neg, ht, h1.2]
  norm_num

/-- **The chain rule on the curve.** If `G(ρ) + t V(ρ) = 0` then `V(ρ)² · dt = −(G'V − GV')(ρ) · dρ`. -/
theorem chain_rule {ρ t : M} {G V : K[X]} (hev : aeval ρ G + t * aeval ρ V = 0) :
    (aeval ρ V) ^ 2 * W.differentialCoeff (KaehlerDifferential.D K M t) =
      -(aeval ρ (derivative G * V - G * derivative V) * W.differentialCoeff (KaehlerDifferential.D K M ρ)) := by
  have hD := congrArg (KaehlerDifferential.D K M) hev
  rw [map_add, Derivation.leibniz, Derivation.map_aeval, Derivation.map_aeval, map_zero] at hD
  have hc := congrArg W.differentialCoeff hD
  rw [differentialCoeff_add, differentialCoeff_add, W.differentialCoeff_smul, W.differentialCoeff_smul,
    W.differentialCoeff_smul, W.differentialCoeff_smul, W.differentialCoeff_zero] at hc
  simp only [map_sub, map_mul]
  linear_combination (aeval ρ V) * hc -
    (aeval ρ (derivative V) * W.differentialCoeff (KaehlerDifferential.D K M ρ)) * hev

end Diff

/-! ### The cover along `v`: a ramified place over `t = c₀` -/

section Cover

attribute [local instance] LineCover.placeAction

omit [Fintype k] in
/-- **The residues at a place over `t = c`** (`DirGenus.residues_of_restrict_eq`, with the residue relation kept): the roots of
block `i` lie in `O_W`, their residues `f a` satisfy `gᵢ + c·v = ∏ₐ (X − f a)`, and the stabilizer keeps them. -/
theorem residues_spec {m n : ℕ} (g : Fin m → k[X]) (v : k[X]) (W : Place (Kbar k) (dirCover k g v)) (c : Kbar k)
    (hW : W.restrict (RatFunc (Kbar k)) = RationalFunctionField.placeOfPoint (Kbar k) c)
    {ρ : Fin m → Fin n → dirCover k g v}
    (hρ : ∀ i, (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) = ∏ a, (X - C (ρ i a)))
    (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2))
    (τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v)
    (hτ : SemilinearAut.ofAlgAut (τ.restrictScalars (Kbar k)) • W = W) (i : Fin m) :
    ∃ (mem : ∀ a, ρ i a ∈ W.toValuationSubring) (f : Fin n → Kbar k),
      (∀ a, algebraMap (Kbar k) W.ResidueField (f a) =
        IsLocalRing.residue W.toValuationSubring ⟨ρ i a, mem a⟩) ∧
      (∀ a, f (DirMonodromy.blockHom hρ hρinj τ i a) = f a) ∧
      (g i).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k)) = ∏ a, (X - C (f a)) := by
  obtain ⟨ht, hc⟩ := GenusBound.residue_X_of_restrict_eq W c hW
  have hrat : W.IsRational := Place.isRational_of_isAlgClosed W
  have mem : ∀ a, ρ i a ∈ W.toValuationSubring := fun a => DirMonodromy.dir_root_mem g v W ht hρ i a
  have hf : ∀ a, ∃ x : Kbar k, algebraMap (Kbar k) W.ResidueField x =
      IsLocalRing.residue W.toValuationSubring ⟨ρ i a, mem a⟩ := fun a => hrat _
  choose f hf using hf
  refine ⟨mem, f, hf, fun a => ?_, ?_⟩
  · apply (algebraMap (Kbar k) W.ResidueField).injective
    rw [hf, hf]
    obtain ⟨h1, h2⟩ := GenusBound.apply_mem_and_residue_eq W hrat (τ.restrictScalars (Kbar k)) hτ (mem a)
    have e : (⟨ρ i (DirMonodromy.blockHom hρ hρinj τ i a), mem _⟩ : W.toValuationSubring) =
        ⟨(τ.restrictScalars (Kbar k)) (ρ i a), h1⟩ :=
      Subtype.ext (DirMonodromy.blockHom_spec hρ hρinj τ i a).symm
    rw [e]
    exact h2
  · apply Polynomial.map_injective (algebraMap (Kbar k) W.ResidueField)
      (algebraMap (Kbar k) W.ResidueField).injective
    have hlift : DirMonodromy.finLift g v W ht i = ∏ a, (X - C (⟨ρ i a, mem a⟩ : W.toValuationSubring)) := by
      apply Polynomial.map_injective W.toValuationSubring.subtype Subtype.val_injective
      rw [DirMonodromy.map_subtype_finLift, hρ i, Polynomial.map_prod]
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl
    rw [← DirMonodromy.map_residue_finLift g v W ht c hc i, hlift, Polynomial.map_prod, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hf]

omit [Fintype k] in
/-- A root `ρ` of `gᵢ + t·v` satisfies `gᵢ(ρ) + t·v(ρ) = 0`, with `gᵢ, v` read over `K`. -/
theorem aeval_rho_eq {m n : ℕ} (g : Fin m → k[X]) (v : k[X]) {ρ : Fin m → Fin n → dirCover k g v}
    (hρ : ∀ i, (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) = ∏ a, (X - C (ρ i a)))
    (i : Fin m) (a : Fin n) :
    aeval (ρ i a) ((g i).map (algebraMap k (Kbar k))) +
      algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X * aeval (ρ i a) (v.map (algebraMap k (Kbar k))) = 0 := by
  have h := FrobeniusLift.eval_prod_X_sub_C_self (ρ i) a
  rw [← hρ i, eval_map_algebraMap, DirLift.dirFactor_eq, map_add, map_mul, aeval_C,
    aeval_map_algebraMap (RatFunc (Kbar k)) (ρ i a) ((g i).map (algebraMap k (Kbar k))),
    aeval_map_algebraMap (RatFunc (Kbar k)) (ρ i a) (v.map (algebraMap k (Kbar k)))] at h
  exact h

omit [Fintype k] in
/-- A root `ρ` of `gᵢ + t·v` is not a constant: else `t = −gᵢ(γ)/v(γ) ∈ K`, or `gᵢ, v` share the root `γ`. -/
theorem rho_sub_ne_zero {m n : ℕ} (g : Fin m → k[X]) (v : k[X]) (hcop : ∀ i, IsCoprime (g i) v)
    {ρ : Fin m → Fin n → dirCover k g v}
    (hρ : ∀ i, (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) = ∏ a, (X - C (ρ i a)))
    (i : Fin m) (a : Fin n) (γ : Kbar k) : ρ i a - algebraMap (Kbar k) (dirCover k g v) γ ≠ 0 := by
  intro h0
  have hev := aeval_rho_eq g v hρ i a
  rw [sub_eq_zero.mp h0, aeval_algebraMap_apply_eq_algebraMap_eval,
    aeval_algebraMap_apply_eq_algebraMap_eval] at hev
  have hGV : IsCoprime ((g i).map (algebraMap k (Kbar k))) (v.map (algebraMap k (Kbar k))) :=
    (isCoprime_map _).mpr (hcop i)
  have htr := LineCover.transcendental_image_X (Kbar k) (dirCover k g v)
  by_cases hV : (v.map (algebraMap k (Kbar k))).eval γ = 0
  · rw [hV, map_zero, mul_zero, add_zero] at hev
    have hG0 : ((g i).map (algebraMap k (Kbar k))).eval γ = 0 :=
      (algebraMap (Kbar k) (dirCover k g v)).injective (hev.trans (map_zero _).symm)
    exact FrobeniusLift.not_isCoprime_of_common_root hG0 hV hGV
  · apply htr
    have hVm : algebraMap (Kbar k) (dirCover k g v) ((v.map (algebraMap k (Kbar k))).eval γ) ≠ 0 :=
      (_root_.map_ne_zero _).mpr hV
    have e : algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X =
        algebraMap (Kbar k) (dirCover k g v)
          (-((g i).map (algebraMap k (Kbar k))).eval γ / (v.map (algebraMap k (Kbar k))).eval γ) := by
      rw [map_div₀, map_neg, eq_div_iff hVm]
      linear_combination hev
    rw [e]
    exact isAlgebraic_algebraMap _

open Classical in
/-- **The different at a ramified place, in characteristic `2` as in any other.** At a place `W` over `t = c₀` with `e_W ≠ 1`,
`dt/dπ_W ≠ 0` and `ord_W(dt/dπ_W) ≤ 2n − 2`. A nontrivial `τ` of the stabilizer moves a root `ρ` of block `i`; its residue `β` is
a root of `H = gᵢ + c₀v` of multiplicity `≥ 2`, and `ord_W H(ρ) = mult_β(H) · ord_W(ρ − β) = ord_W(t − c₀) = e_W ≤ 2`, so
`ρ − β` is a local parameter. By the chain rule `v(ρ)² dt = −Wᵢ(ρ) dρ`, `ord_W(dt/dπ_W) = ord_W Wᵢ(ρ) = mult_β(Wᵢ) ≤ 2n − 2`,
`Wᵢ = gᵢ'v − gᵢv' ≠ 0`. -/
theorem wild_bound {m n : ℕ} (hn : 2 ≤ n) {g : Fin m → k[X]} {v : k[X]}
    (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n) (hv : v.natDegree + 1 = n) (hvs : v.Separable)
    (hcop : ∀ i, IsCoprime (g i) v)
    (hmorse : ∀ i (c : Kbar k),
      n ≤ ((g i).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).roots.toFinset.card + 1)
    (hone : ∀ (c : Kbar k) (i j : Fin m), i ≠ j →
      ((g i).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).Separable ∨
      ((g j).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).Separable)
    {ρ : Fin m → Fin n → dirCover k g v}
    (hρ : ∀ i, (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) = ∏ a, (X - C (ρ i a)))
    (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2))
    [IsGalois (RatFunc (Kbar k)) (dirCover k g v)] [IsCurveOver (Kbar k) (dirCover k g v)]
    [∀ W : Place (Kbar k) (dirCover k g v), W.DCoordGenerates] [Nontrivial Ω[dirCover k g v⁄Kbar k]]
    (hreg : ∀ (w : Place (Kbar k) (dirCover k g v)) (u : dirCover k g v), u ≠ 0 → w.ord u = 0 →
      w.differentialCoeff (KaehlerDifferential.D (Kbar k) (dirCover k g v) u) = 0 ∨
        0 ≤ w.ord (w.differentialCoeff (KaehlerDifferential.D (Kbar k) (dirCover k g v) u)))
    (W : Place (Kbar k) (dirCover k g v)) (c₀ : Kbar k)
    (hW : W.restrict (RatFunc (Kbar k)) = RationalFunctionField.placeOfPoint (Kbar k) c₀)
    (he : W.ramificationIndex (RatFunc (Kbar k)) ≠ 1) :
    W.differentialCoeff (KaehlerDifferential.D (Kbar k) (dirCover k g v)
        (algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X)) ≠ 0 ∧
      W.ord (W.differentialCoeff (KaehlerDifferential.D (Kbar k) (dirCover k g v)
        (algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X))) ≤ 2 * (n : ℤ) - 2 := by
  -- a nontrivial element of the stabilizer, moving a root of some block
  obtain ⟨τ, hτ, hτ1⟩ : ∃ τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v,
      SemilinearAut.ofAlgAut (τ.restrictScalars (Kbar k)) • W = W ∧ τ ≠ 1 := by
    by_contra h
    push Not at h
    exact he (DirGenus.ramificationIndex_eq_one_of_forall W h)
  obtain ⟨i, hi⟩ : ∃ i, DirMonodromy.blockHom hρ hρinj τ i ≠ 1 := by
    by_contra h
    push Not at h
    exact hτ1 (DirGenus.eq_one_of_blockHom_eq_one hρ hρinj τ h)
  obtain ⟨a₀, ha₀⟩ : ∃ a, DirMonodromy.blockHom hρ hρinj τ i a ≠ a := by
    by_contra h
    push Not at h
    exact hi (Equiv.ext fun a => by simpa using h a)
  obtain ⟨mem, f, hfres, hfσ, hfprod⟩ := residues_spec g v W c₀ hW hρ hρinj τ hτ i
  have hK := rho_sub_ne_zero g v hcop hρ i a₀
  -- `ord_W(ρ − β) > 0`, `β` the residue of `ρ`
  have hpos : 0 < W.ord (ρ i a₀ - algebraMap (Kbar k) (dirCover k g v) (f a₀)) := by
    have hmem : ρ i a₀ - algebraMap (Kbar k) (dirCover k g v) (f a₀) ∈ W.toValuationSubring :=
      sub_mem (mem a₀) (W.algebraMap_mem' (f a₀))
    apply ord_pos_of_residue_eq_zero W hmem (hK (f a₀))
    have hsub : (⟨ρ i a₀ - algebraMap (Kbar k) (dirCover k g v) (f a₀), hmem⟩ : W.toValuationSubring) =
        ⟨ρ i a₀, mem a₀⟩ - algebraMap (Kbar k) W.toValuationSubring (f a₀) := rfl
    rw [hsub, map_sub, ← hfres a₀, sub_eq_zero]
    rfl
  -- the polynomials over `K`
  set G : (Kbar k)[X] := (g i).map (algebraMap k (Kbar k)) with hGdef
  set V : (Kbar k)[X] := v.map (algebraMap k (Kbar k)) with hVdef
  have hGV : IsCoprime G V := (isCoprime_map _).mpr (hcop i)
  have hGd : G.natDegree = V.natDegree + 1 := by
    rw [hGdef, hVdef, natDegree_map, natDegree_map, (hg i).2, hv]
  have hV0 : V ≠ 0 := by
    intro h0
    rw [h0, isCoprime_zero_right] at hGV
    have := natDegree_eq_zero_of_isUnit hGV
    omega
  have hev := aeval_rho_eq g v hρ i a₀
  rw [← hGdef, ← hVdef] at hev
  -- `v(β) ≠ 0`, so `ord_W v(ρ) = 0`
  have hHβ : (G + C c₀ * V).eval (f a₀) = 0 := by
    rw [hfprod]
    exact FrobeniusLift.eval_prod_X_sub_C_self f a₀
  have hVβ : V.eval (f a₀) ≠ 0 := by
    intro h0
    rw [eval_add, eval_mul, eval_C, h0, mul_zero, add_zero] at hHβ
    exact FrobeniusLift.not_isCoprime_of_common_root hHβ h0 hGV
  obtain ⟨hVρ0, hVρ⟩ := ord_aeval_eq W hpos hK hV0
  rw [rootMultiplicity_eq_zero (by simpa [IsRoot.def] using hVβ), Nat.cast_zero, zero_mul] at hVρ
  -- `ord_W H(ρ) = e_W`
  have hH0 : G + C c₀ * V ≠ 0 := by
    rw [hfprod]
    exact (monic_prod_of_monic _ _ fun a _ => monic_X_sub_C _).ne_zero
  obtain ⟨-, hHρ⟩ := ord_aeval_eq W hpos hK hH0
  have ht0 : algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X - algebraMap (Kbar k) (dirCover k g v) c₀ ≠ 0 := by
    intro h0
    apply LineCover.transcendental_image_X (Kbar k) (dirCover k g v)
    rw [sub_eq_zero.mp h0]
    exact isAlgebraic_algebraMap _
  have hHe : W.ord (aeval (ρ i a₀) (G + C c₀ * V)) = W.ramificationIndex (RatFunc (Kbar k)) := by
    have hH : aeval (ρ i a₀) (G + C c₀ * V) =
        -((algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X - algebraMap (Kbar k) (dirCover k g v) c₀) *
          aeval (ρ i a₀) V) := by
      rw [map_add, map_mul, aeval_C]
      linear_combination hev
    rw [hH, Place.ord_neg, W.ord_mul ht0 hVρ0, ord_X_sub_of_restrict_eq W c₀ hW, hVρ, add_zero]
  -- `mult_β H ≥ 2`: `τ` swaps `a₀` with a root of the same residue
  have hmult : 2 ≤ (G + C c₀ * V).rootMultiplicity (f a₀) := by
    rw [le_rootMultiplicity_iff hH0, hfprod]
    have hd := Finset.prod_dvd_prod_of_subset ({a₀, DirMonodromy.blockHom hρ hρinj τ i a₀} : Finset (Fin n))
      Finset.univ (fun a => X - C (f a)) (Finset.subset_univ _)
    rw [Finset.prod_pair (Ne.symm ha₀), hfσ a₀] at hd
    rw [sq]
    exact hd
  -- `e_W ≤ 2`
  have he2 : W.ramificationIndex (RatFunc (Kbar k)) ≤ 2 := by
    rw [← LineCover.card_stabilizer_eq (K := Kbar k) (E := RatFunc (Kbar k)) W
      (IsCurveOver.deg_eq_one_of_isAlgClosed W)]
    exact DirGenus.card_stabilizer_le_two hg hv hvs hmorse hone hρ hρinj W
  -- so `ρ − β` is a local parameter
  have ho1 : W.ord (ρ i a₀ - algebraMap (Kbar k) (dirCover k g v) (f a₀)) = 1 := by
    have h1 : ((G + C c₀ * V).rootMultiplicity (f a₀) : ℤ) *
        W.ord (ρ i a₀ - algebraMap (Kbar k) (dirCover k g v) (f a₀)) ≤ 2 := by
      rw [← hHρ, hHe]
      exact_mod_cast he2
    have h2 : (2 : ℤ) ≤ (G + C c₀ * V).rootMultiplicity (f a₀) := by exact_mod_cast hmult
    have h3 : W.ord (ρ i a₀ - algebraMap (Kbar k) (dirCover k g v) (f a₀)) ≤ 1 := by nlinarith
    omega
  have hDρ := differentialCoeff_D_of_ord_eq_one W hreg ho1
  rw [map_sub, Derivation.map_algebraMap, sub_zero] at hDρ
  -- the chain rule and the order of `Wᵢ(ρ)`
  have hchain := chain_rule W hev
  have hWp0 : derivative G * V - G * derivative V ≠ 0 := DirLift.W_ne_zero ((hg i).1.map _) hGd hV0
  obtain ⟨hWρ0, hWρ⟩ := ord_aeval_eq W hpos hK hWp0
  rw [ho1, mul_one] at hWρ
  have hct : W.differentialCoeff (KaehlerDifferential.D (Kbar k) (dirCover k g v)
      (algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, eq_comm, neg_eq_zero] at hchain
    exact mul_ne_zero hWρ0 hDρ.1 hchain
  refine ⟨hct, ?_⟩
  have hords := congrArg W.ord hchain
  rw [W.ord_mul (pow_ne_zero 2 hVρ0) hct, Place.ord_neg, W.ord_mul hWρ0 hDρ.1, hDρ.2, add_zero, hWρ, sq,
    W.ord_mul hVρ0 hVρ0, hVρ, add_zero, zero_add] at hords
  rw [hords]
  have hle1 : (derivative G * V - G * derivative V).rootMultiplicity (f a₀) ≤
      (derivative G * V - G * derivative V).natDegree := by
    rw [← count_roots]
    exact (Multiset.count_le_card _ _).trans (card_roots' _)
  have hle2 := DirGenus.natDegree_W_le hn (G := G) (V := V) (by rw [hGdef, (hg i).1.natDegree_map, (hg i).2])
    (by rw [hVdef, natDegree_map, hv])
  have := hle1.trans hle2
  omega

end Cover

end DirGenusTwo

open AlgebraicCurve LineCover DirGenus

open Classical in
/-- **The genus of the cover along a direction `v`, in characteristic `2`.** For a finite field `k` with `char k = 2`, distinct
monic `gᵢ ∈ k[X]` of degree `n ≥ 2`, `v ∈ k[X]` separable of degree `n − 1` and coprime to every `gᵢ`, with each `gᵢ + c·v`
having at most one collision of roots (`hmorse`) and at most one `gᵢ + c·v` inseparable at each `c` (`hone`), the splitting
field `M` of `∏ᵢ (gᵢ + t·v)` over `k̄(t)` has `2 g(M) ≤ 2 m² n² [M : k̄(t)]`. The inertia groups have order `≤ 2` and are wild,
so the different is bounded directly: `2g − 2 = Σ_W ord_W(dt)`, `ord_W(dt) = −2` over `∞`, `0` at the unramified finite places and
`≤ 2n − 2 = (n − 1) e_W` at the ramified ones (`DirGenusTwo.wild_bound`), which lie over the `≤ m(2n − 2)` points of
`dirBadSet`. The proof does not use `ringChar k = 2`. -/
theorem dir_genus_le_two {m n : ℕ} (hn : 2 ≤ n) (g : Fin m → k[X]) (v : k[X])
    (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n) (hv : v.natDegree + 1 = n) (hvs : v.Separable)
    (hcop : ∀ i, IsCoprime (g i) v) (hinj : Function.Injective g) (h2 : ringChar k = 2)
    [IsGalois (RatFunc (Kbar k)) (dirCover k g v)] [AlgebraicCurve.IsCurveOver (Kbar k) (dirCover k g v)]
    (hfg : ∃ s : Finset (dirCover k g v), IntermediateField.adjoin (Kbar k) (s : Set (dirCover k g v)) = ⊤)
    (hmorse : ∀ i (c : Kbar k),
      n ≤ ((g i).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).roots.toFinset.card + 1)
    (hone : ∀ (c : Kbar k) (i j : Fin m), i ≠ j →
      ((g i).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).Separable ∨
      ((g j).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).Separable) :
    2 * AlgebraicCurve.genusFF (Kbar k) (dirCover k g v) ≤
      2 * m ^ 2 * n ^ 2 * Module.finrank (RatFunc (Kbar k)) (dirCover k g v) := by
  classical
  obtain ⟨ρ, hρ, hρinj⟩ := dir_exists_roots g v hg hv hcop hinj
  set N := Module.finrank (RatFunc (Kbar k)) (dirCover k g v) with hN
  obtain ⟨x, hx, hfin, hsep⟩ := exists_separating (Kbar k) (dirCover k g v)
  have := essFiniteType_pkg x hx hfin
  have := hasCanonicalDivisor_pkg x hx hfin hsep
  have := dCoordGenerates_pkg x hx hfin hsep
  have hreg := localUnitDerivativeRegular_pkg x hx hfin hsep
  have : Nontrivial Ω[dirCover k g v⁄Kbar k] :=
    Module.nontrivial_of_finrank_eq_succ (IsCurveOver.kaehler_free_rank_one (K := Kbar k) (F := dirCover k g v)).2
  have hdeg : ∀ W : Place (Kbar k) (dirCover k g v), W.deg = 1 := IsCurveOver.deg_eq_one_of_isAlgClosed
  -- over `∞`: unramified, and `ord_W(dt) = −2`
  have hinf : ∀ W : Place (Kbar k) (dirCover k g v),
      W.restrict (RatFunc (Kbar k)) = RationalFunctionField.placeInfty (Kbar k) →
      W.ramificationIndex (RatFunc (Kbar k)) = 1 ∧
      W.differentialCoeff (KaehlerDifferential.D (Kbar k) (dirCover k g v)
        (algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X)) ≠ 0 ∧
      W.ordDifferential (KaehlerDifferential.D (Kbar k) (dirCover k g v)
        (algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X)) = -2 := by
    intro W hW
    have hX : algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X ∉ W.toValuationSubring := by
      intro hmem
      have ht0 : algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X ≠ 0 :=
        (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
      have h1 := (P2M.Dup.AlgebraicCurve.Place.mem_iff_ord_nonneg W ht0).mp hmem
      rw [DirGenusTwo.ord_X_of_restrict_infty W hW] at h1
      have hpos : (0 : ℤ) < (W.ramificationIndex (RatFunc (Kbar k)) : ℤ) := by
        exact_mod_cast W.ramificationIndex_pos (F := RatFunc (Kbar k))
      linarith
    have he : W.ramificationIndex (RatFunc (Kbar k)) = 1 :=
      ramificationIndex_eq_one_of_forall W fun τ hτ => dir_stabilizer_infty g v hg hv hvs ρ hρ W hX τ hτ
    have hord : W.ord (algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X) = -1 := by
      rw [DirGenusTwo.ord_X_of_restrict_infty W hW, he, Nat.cast_one]
    exact ⟨he, DirGenusTwo.differentialCoeff_D_of_ord_eq_neg_one W hreg hord⟩
  -- over a finite point, unramified: `ord_W(dt) = 0`
  have htame : ∀ (W : Place (Kbar k) (dirCover k g v)) (c : Kbar k),
      W.restrict (RatFunc (Kbar k)) = RationalFunctionField.placeOfPoint (Kbar k) c →
      W.ramificationIndex (RatFunc (Kbar k)) = 1 →
      W.differentialCoeff (KaehlerDifferential.D (Kbar k) (dirCover k g v)
        (algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X)) ≠ 0 ∧
      W.ordDifferential (KaehlerDifferential.D (Kbar k) (dirCover k g v)
        (algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X)) = 0 := by
    intro W c hW he
    have hord : W.ord (algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X -
        algebraMap (Kbar k) (dirCover k g v) c) = 1 := by
      rw [DirGenusTwo.ord_X_sub_of_restrict_eq W c hW, he, Nat.cast_one]
    have h := DirGenusTwo.differentialCoeff_D_of_ord_eq_one W hreg hord
    rw [map_sub, Derivation.map_algebraMap, sub_zero] at h
    exact h
  -- over a finite point, ramified (wild): `ord_W(dt) ≤ 2n − 2`
  have hwild : ∀ (W : Place (Kbar k) (dirCover k g v)) (c : Kbar k),
      W.restrict (RatFunc (Kbar k)) = RationalFunctionField.placeOfPoint (Kbar k) c →
      W.ramificationIndex (RatFunc (Kbar k)) ≠ 1 →
      W.differentialCoeff (KaehlerDifferential.D (Kbar k) (dirCover k g v)
        (algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X)) ≠ 0 ∧
      W.ordDifferential (KaehlerDifferential.D (Kbar k) (dirCover k g v)
        (algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X)) ≤ 2 * (n : ℤ) - 2 :=
    fun W c hW he => DirGenusTwo.wild_bound hn hg hv hvs hcop hmorse hone hρ hρinj hreg W c hW he
  -- `dt ≠ 0`
  have hall : ∀ W : Place (Kbar k) (dirCover k g v),
      W.differentialCoeff (KaehlerDifferential.D (Kbar k) (dirCover k g v)
        (algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X)) ≠ 0 := by
    intro W
    rcases P2M.Dup.AlgebraicCurve.RationalFunctionField.eq_placeOfPoint_or_eq_placeInfty (Kbar k)
      (W.restrict (RatFunc (Kbar k))) with ⟨c, hc⟩ | hc
    · by_cases he : W.ramificationIndex (RatFunc (Kbar k)) = 1
      · exact (htame W c hc he).1
      · exact (hwild W c hc he).1
    · exact (hinf W hc).2.1
  obtain ⟨w₀⟩ := (stichtenothGenusExists_pkg x hx hfin hsep).1
  have hω0 : KaehlerDifferential.D (Kbar k) (dirCover k g v)
      (algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X) ≠ 0 := by
    intro h0
    apply hall w₀
    rw [h0]
    exact w₀.differentialCoeff_zero
  -- `2g − 2 = deg (dt) = Σ_W ord_W(dt)`
  have hK := degree_canonical_pkg x hx hfin hsep hω0
  rw [genus_eq_genusFF_pkg x hx hfin hsep] at hK
  have hDapp := canonicalDivisorOf_apply hω0
  have hdegsum : Divisor.degree (canonicalDivisorOf hω0) =
      ∑ W ∈ (canonicalDivisorOf hω0).support, canonicalDivisorOf hω0 W := by
    have h : Divisor.degree (canonicalDivisorOf hω0) =
        ∑ W ∈ (canonicalDivisorOf hω0).support, canonicalDivisorOf hω0 W * (W.deg : ℤ) := by
      simp [Divisor.degree, Finsupp.sum]
    rw [h]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [hdeg W, Nat.cast_one, mul_one]
  -- the divisor of `dt` lives over `∞` and the bad points
  set Bad : Finset (Place (Kbar k) (RatFunc (Kbar k))) :=
    (dirBadSet g v).image (RationalFunctionField.placeOfPoint (Kbar k)) with hBaddef
  have hinfBad : RationalFunctionField.placeInfty (Kbar k) ∉ Bad := by
    intro h
    obtain ⟨c, -, hc⟩ := Finset.mem_image.mp h
    exact P2M.Dup.AlgebraicCurve.RationalFunctionField.placeOfPoint_ne_placeInfty (Kbar k) c hc
  have hsupp : (canonicalDivisorOf hω0).support ⊆
      (insert (RationalFunctionField.placeInfty (Kbar k)) Bad).biUnion fun P => P.fiber (dirCover k g v) := by
    intro W hW
    rw [Finsupp.mem_support_iff, hDapp] at hW
    rw [Finset.mem_biUnion]
    refine ⟨W.restrict (RatFunc (Kbar k)), ?_, Place.restrict_mem_fiber W⟩
    rcases P2M.Dup.AlgebraicCurve.RationalFunctionField.eq_placeOfPoint_or_eq_placeInfty (Kbar k)
      (W.restrict (RatFunc (Kbar k))) with ⟨c, hc⟩ | hc
    · rw [hc]
      apply Finset.mem_insert_of_mem
      by_cases hcB : c ∈ dirBadSet g v
      · exact Finset.mem_image_of_mem _ hcB
      · exfalso
        apply hW
        have hsep' : ∀ i, ((g i).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).Separable := by
          intro i
          by_contra hns
          exact hcB (mem_dirBadSet_of_not_separable g v hg hv hcop c i hns)
        exact (htame W c hc (ramificationIndex_eq_one_of_separable g v hρ hρinj W c hc hsep')).2
    · rw [hc]
      exact Finset.mem_insert_self _ _
  have hdisj : (↑(insert (RationalFunctionField.placeInfty (Kbar k)) Bad) :
      Set (Place (Kbar k) (RatFunc (Kbar k)))).PairwiseDisjoint (fun P => P.fiber (dirCover k g v)) := by
    intro P _ P' _ hPP'
    rw [Function.onFun, Finset.disjoint_left]
    intro W hW hW'
    exact hPP' ((Place.mem_fiber.mp hW).symm.trans (Place.mem_fiber.mp hW'))
  have hsumT : ∑ W ∈ (canonicalDivisorOf hω0).support, canonicalDivisorOf hω0 W =
      ∑ W ∈ (insert (RationalFunctionField.placeInfty (Kbar k)) Bad).biUnion
        (fun P => P.fiber (dirCover k g v)), canonicalDivisorOf hω0 W :=
    Finset.sum_subset hsupp fun W _ hW => Finsupp.notMem_support_iff.mp hW
  rw [Finset.sum_biUnion hdisj, Finset.sum_insert hinfBad] at hsumT
  -- the fibre over `∞`: `N` places, each `−2`
  have hfibinf : ∑ W ∈ (RationalFunctionField.placeInfty (Kbar k)).fiber (dirCover k g v),
      canonicalDivisorOf hω0 W = -2 * (N : ℤ) := by
    have hsumN := Place.sum_ramificationIndex_mul_inertiaDeg (K := Kbar k) (F := RatFunc (Kbar k))
      (F' := dirCover k g v) (RationalFunctionField.placeInfty (Kbar k))
    have h1 : ∀ W ∈ (RationalFunctionField.placeInfty (Kbar k)).fiber (dirCover k g v),
        canonicalDivisorOf hω0 W = -2 * ((W.ramificationIndex (RatFunc (Kbar k)) : ℤ) *
          (W.inertiaDeg (RatFunc (Kbar k)) : ℤ)) := by
      intro W hW
      obtain ⟨he, -, hord⟩ := hinf W (Place.mem_fiber.mp hW)
      rw [hDapp, hord, he, inertiaDeg_eq_one_of_deg_eq_one W (hdeg W)]
      norm_num
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hsumN]
  -- a fibre over a bad point: at most `(n − 1) N`
  have hfibbad : ∀ P ∈ Bad, ∑ W ∈ P.fiber (dirCover k g v), canonicalDivisorOf hω0 W ≤ ((n : ℤ) - 1) * N := by
    intro P hP
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hP
    rw [hN, ← Place.sum_ramificationIndex_mul_inertiaDeg (K := Kbar k) (F := RatFunc (Kbar k))
      (F' := dirCover k g v) (RationalFunctionField.placeOfPoint (Kbar k) c), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro W hW
    have hW' := Place.mem_fiber.mp hW
    rw [hDapp, inertiaDeg_eq_one_of_deg_eq_one W (hdeg W), Nat.cast_one, mul_one]
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
    by_cases he : W.ramificationIndex (RatFunc (Kbar k)) = 1
    · rw [(htame W c hW' he).2, he, Nat.cast_one]
      linarith
    · have h := (hwild W c hW' he).2
      have he2 : 2 ≤ W.ramificationIndex (RatFunc (Kbar k)) := by
        have := W.ramificationIndex_pos (F := RatFunc (Kbar k))
        omega
      have he2' : (2 : ℤ) ≤ W.ramificationIndex (RatFunc (Kbar k)) := by exact_mod_cast he2
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (n : ℤ) - 1 by linarith)
        (show (0 : ℤ) ≤ (W.ramificationIndex (RatFunc (Kbar k)) : ℤ) - 2 by linarith)]
  have hbadsum : ∑ P ∈ Bad, ∑ W ∈ P.fiber (dirCover k g v), canonicalDivisorOf hω0 W ≤
      (Bad.card : ℤ) * (((n : ℤ) - 1) * N) := by
    calc _ ≤ ∑ _P ∈ Bad, ((n : ℤ) - 1) * N := Finset.sum_le_sum hfibbad
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmain : 2 * (AlgebraicCurve.genusFF (Kbar k) (dirCover k g v) : ℤ) - 2 ≤
      -2 * (N : ℤ) + (Bad.card : ℤ) * (((n : ℤ) - 1) * N) := by
    have h := hK.symm.trans (hdegsum.trans hsumT)
    rw [hfibinf] at h
    linarith
  -- the count
  have hBad : Bad.card ≤ m * (2 * n - 2) := Finset.card_image_le.trans (card_dirBadSet_le hn g v hg hv)
  have h2n : 2 ≤ 2 * n := by omega
  zify [h2n] at hBad
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast (Module.finrank_pos : 0 < N)
  have hnN : (0 : ℤ) ≤ ((n : ℤ) - 1) * N := mul_nonneg (by linarith) (by linarith)
  have h1 : (Bad.card : ℤ) * (((n : ℤ) - 1) * N) ≤ ((m : ℤ) * (2 * n - 2)) * (((n : ℤ) - 1) * N) :=
    mul_le_mul_of_nonneg_right hBad hnN
  have hmm : (m : ℤ) ≤ (m : ℤ) ^ 2 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have : (1 : ℤ) ≤ m := by exact_mod_cast h
      nlinarith
  have h3 : ((m : ℤ) * (2 * n - 2)) * ((n : ℤ) - 1) ≤ 2 * (m : ℤ) ^ 2 * (n : ℤ) ^ 2 := by
    have e : ((m : ℤ) * (2 * n - 2)) * ((n : ℤ) - 1) = 2 * ((m : ℤ) * ((n : ℤ) - 1) ^ 2) := by ring
    have hsq : ((n : ℤ) - 1) ^ 2 ≤ (n : ℤ) ^ 2 := by nlinarith
    have h4 : (m : ℤ) * ((n : ℤ) - 1) ^ 2 ≤ (m : ℤ) * (n : ℤ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have h5 : (m : ℤ) * (n : ℤ) ^ 2 ≤ (m : ℤ) ^ 2 * (n : ℤ) ^ 2 :=
      mul_le_mul_of_nonneg_right hmm (by positivity)
    rw [e]
    linarith
  have h6 : ((m : ℤ) * (2 * n - 2)) * (((n : ℤ) - 1) * N) ≤ 2 * (m : ℤ) ^ 2 * (n : ℤ) ^ 2 * N := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have hfinal : ((2 * AlgebraicCurve.genusFF (Kbar k) (dirCover k g v) : ℕ) : ℤ) ≤
      ((2 * m ^ 2 * n ^ 2 * N : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hfinal

end RH.PrimeTuples

#print axioms RH.PrimeTuples.dir_genus_le_two
