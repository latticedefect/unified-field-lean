import Vendor.Whole.Dec29.WeilFamily.Monodromy
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.FlatStalkTrace

/-!
# A tower of free `ℤ/ℓⁿ⁺¹`-modules with `ι ∘ T = ℓ` is trivialized

Tom, 2026-12-29: "build the universal curve for tau too".

`LevelTrivialization` (Monodromy.lean) asks for equivariant transitions `Tₙ : Mₙ₊₁ → Mₙ` and coordinates
`Mₙ ≃ (ℤ/ℓⁿ⁺¹)ʳ` carrying `Tₙ` to reduction. For `Mₙ = R¹toU_*(ℤ/ℓⁿ⁺¹)` the transitions come from the reduction
`ℤ/ℓⁿ⁺² → ℤ/ℓⁿ⁺¹`, and the inclusion `ℤ/ℓⁿ⁺¹ → ℤ/ℓⁿ⁺²`, `a ↦ ℓ a`, gives `ιₙ : Mₙ → Mₙ₊₁` with `ιₙ ∘ Tₙ = ℓ`, since the
composite of the two coefficient maps is multiplication by `ℓ` on `ℤ/ℓⁿ⁺²`. This file shows that this functoriality
and the level-wise shape `Mₙ ≃+ (ℤ/ℓⁿ⁺¹)ʳ` are all that is needed. No long exact sequence is used, and no compatibility
of the level-wise isomorphisms with `n`:

* `natCard_nsmul_eq_zero_pi_le`: `#{v ∈ (ℤ/m)ʳ : ℓ v = 0} ≤ ℓʳ` (Mathlib's `IsAddCyclic.card_nsmul_eq_zero_le`);
* **`surjective_of_tower`**: `ker Tₙ ⊆ Mₙ₊₁[ℓ]` has at most `ℓʳ` elements, so `#im Tₙ ≥ ℓ^{(n+2)r}/ℓʳ = #Mₙ` and
  `Tₙ` is onto;
* `isPowExact_of_addEquiv_pi`: `Mₙ₊₁` is flat over `ℤ/ℓⁿ⁺²` (the port's `isPowExact_finsupp`), so `ker Tₙ = ℓⁿ⁺¹ Mₙ₊₁`;
* `towerBasis`: bases lifted level by level with the port's `Stacks.EtaleCohomology.basisOfLift`;
* **`levelTrivialization_of_tower`**: the `LevelTrivialization` of a tower of finite continuous modules from
  equivariant `Tₙ`, any additive `ιₙ` with `ιₙ ∘ Tₙ = ℓ`, and abstract additive isomorphisms `Mₙ ≃+ (ℤ/ℓⁿ⁺¹)ʳ`.

Not in `Vendor.lean`: it imports the AxiomWeil port.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory

universe u v

namespace RH.WeilFamily

section Algebra

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

local instance neZero_pow_succ' (n : ℕ) : NeZero (ℓ ^ (n + 1)) :=
  ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩

/-- **`#{v ∈ (ℤ/m)ʳ : ℓ v = 0} ≤ ℓʳ`**: coordinatewise, `ℤ/m` is cyclic, so it has at most `ℓ` elements killed by
`ℓ` (`IsAddCyclic.card_nsmul_eq_zero_le`). -/
theorem natCard_nsmul_eq_zero_pi_le (r m : ℕ) [NeZero m] :
    Nat.card {w : Fin r → ZMod m // ℓ • w = 0} ≤ ℓ ^ r := by
  classical
  let e : {w : Fin r → ZMod m // ℓ • w = 0} ≃ (Fin r → {a : ZMod m // ℓ • a = 0}) :=
    { toFun := fun w i => ⟨w.1 i, by simpa using congrFun w.2 i⟩
      invFun := fun w => ⟨fun i => (w i).1, funext fun i => by simpa using (w i).2⟩
      left_inv := fun w => rfl
      right_inv := fun w => rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin r), Fintype.card_fin]
  apply Nat.pow_le_pow_left
  have h := IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod m) (n := ℓ) (Fact.out : ℓ.Prime).pos
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  convert h

variable {V : ℕ → Type v} [∀ n, AddCommGroup (V n)] [∀ n, Module (ZMod (ℓ ^ (n + 1))) (V n)] {r : ℕ}

/-- **An additive map from a `ℤ/ℓⁿ⁺²`-module to a `ℤ/ℓⁿ⁺¹`-module is semilinear over the reduction**: both scalar
actions are the `ℕ`-action through `val`. -/
theorem map_smul_levelCast (n : ℕ) (T : V (n + 1) →+ V n) (c : ZMod (ℓ ^ (n + 1 + 1))) (x : V (n + 1)) :
    T (c • x) = levelCast ℓ n c • T x := by
  have h1 : c • x = c.val • x := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ (n + 1 + 1))), ZMod.natCast_zmod_val]
  rw [h1, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ (n + 1)))]
  congr 1
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

omit [∀ n, Module (ZMod (ℓ ^ (n + 1))) (V n)] in
/-- **The transitions of the tower are onto.** `ιₙ ∘ Tₙ = ℓ` puts `ker Tₙ` inside `Mₙ₊₁[ℓ]`, which has at most `ℓʳ`
elements when `Mₙ₊₁ ≃+ (ℤ/ℓⁿ⁺²)ʳ`; so `#im Tₙ ≥ ℓ^{(n+2)r}/ℓʳ = #Mₙ`. -/
theorem surjective_of_tower (n : ℕ) (T : V (n + 1) →+ V n) (ι : V n →+ V (n + 1))
    (hιT : ∀ y, ι (T y) = ℓ • y) (e₁ : V (n + 1) ≃+ (Fin r → ZMod (ℓ ^ (n + 1 + 1))))
    (e₀ : V n ≃+ (Fin r → ZMod (ℓ ^ (n + 1)))) : Function.Surjective T := by
  have : Finite (V n) := Finite.of_equiv _ e₀.symm.toEquiv
  have : Finite (V (n + 1)) := Finite.of_equiv _ e₁.symm.toEquiv
  have hker : Nat.card T.ker ≤ ℓ ^ r := by
    refine le_trans (Nat.card_le_card_of_injective
      (fun y : T.ker => (⟨e₁ y.1, by
        rw [← map_nsmul, ← hιT, (AddMonoidHom.mem_ker).1 y.2, map_zero, map_zero]⟩ :
          {w : Fin r → ZMod (ℓ ^ (n + 1 + 1)) // ℓ • w = 0})) ?_)
      (natCard_nsmul_eq_zero_pi_le r _)
    intro a b h
    exact Subtype.ext (e₁.injective (congrArg Subtype.val h))
  have hmul : Nat.card T.ker * Nat.card T.range = Nat.card (V (n + 1)) := by
    rw [← AddSubgroup.index_ker]
    exact AddSubgroup.card_mul_index _
  have hc1 : Nat.card (V (n + 1)) = ℓ ^ r * (ℓ ^ (n + 1)) ^ r := by
    rw [Nat.card_congr e₁.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
      Fintype.card_fin, ← mul_pow, ← pow_succ']
  have hc0 : Nat.card (V n) = (ℓ ^ (n + 1)) ^ r := by
    rw [Nat.card_congr e₀.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hpos : 0 < ℓ ^ r := pow_pos (Fact.out : ℓ.Prime).pos r
  have hge : Nat.card (V n) ≤ Nat.card T.range := by
    rw [hc0]
    by_contra hlt
    push Not at hlt
    have : Nat.card T.ker * Nat.card T.range < ℓ ^ r * (ℓ ^ (n + 1)) ^ r :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hker) (Nat.mul_lt_mul_of_pos_left hlt hpos)
    omega
  have htop : T.range = ⊤ :=
    AddSubgroup.eq_top_of_card_eq _ (le_antisymm (Nat.card_le_card_of_injective _ Subtype.coe_injective) hge)
  exact AddMonoidHom.range_eq_top.1 htop

/-- **`Mₙ₊₁` is flat over `ℤ/ℓⁿ⁺²`** when it is additively `(ℤ/ℓⁿ⁺²)ʳ` (the port's `isPowExact_finsupp`). -/
theorem isPowExact_of_addEquiv_pi (m : ℕ) {W : Type v} [AddCommGroup W] (e : W ≃+ (Fin r → ZMod (ℓ ^ m))) :
    Stacks.ZModPrimePower.IsPowExact ℓ m W :=
  Stacks.ZModPrimePower.IsPowExact.of_addEquiv
    ((Finsupp.addEquivFunOnFinite : (Fin r →₀ ZMod (ℓ ^ m)) ≃+ (Fin r → ZMod (ℓ ^ m))).trans e.symm)
    (Stacks.ZModPrimePower.isPowExact_finsupp (Fin r))

omit [∀ n, Module (ZMod (ℓ ^ (n + 1))) (V n)] in
/-- `ker Tₙ = ℓⁿ⁺¹ Mₙ₊₁`: an element of the kernel is killed by `ℓ` (`ιₙ ∘ Tₙ = ℓ`), hence is an `ℓⁿ⁺¹`-multiple by
flatness. -/
theorem exists_eq_pow_nsmul_of_tower (n : ℕ) (T : V (n + 1) →+ V n) (ι : V n →+ V (n + 1))
    (hιT : ∀ y, ι (T y) = ℓ • y) (e₁ : V (n + 1) ≃+ (Fin r → ZMod (ℓ ^ (n + 1 + 1)))) (x : V (n + 1))
    (hx : T x = 0) : ∃ y, x = ℓ ^ (n + 1) • y := by
  have h := isPowExact_of_addEquiv_pi (ℓ := ℓ) (n + 1 + 1) e₁ 1 (by omega) x (by
    rw [pow_one, ← hιT, hx, map_zero])
  obtain ⟨y, hy⟩ := h
  exact ⟨y, by rw [← hy, show n + 1 + 1 - 1 = n + 1 by omega]⟩

variable (T : ∀ n, V (n + 1) →+ V n) (ι : ∀ n, V n →+ V (n + 1)) (hιT : ∀ n y, ι n (T n y) = ℓ • y)
  (e : ∀ n, V n ≃+ (Fin r → ZMod (ℓ ^ (n + 1))))

/-- **The tower of bases**: the basis of `e₀` at level `0`, and at level `n + 1` the port's `basisOfLift` of lifts
along the onto `Tₙ` of the basis at level `n`. -/
def towerBasis : ∀ n, Module.Basis (Fin r) (ZMod (ℓ ^ (n + 1))) (V n)
  | 0 => Module.Basis.ofEquivFun ((e 0).toLinearEquiv (ZMod.map_smul (e 0)))
  | n + 1 =>
    Stacks.EtaleCohomology.basisOfLift (p := ℓ) (n := n) (isPowExact_of_addEquiv_pi (n + 1 + 1) (e (n + 1)))
      (T n) (map_smul_levelCast n (T n)) (exists_eq_pow_nsmul_of_tower n (T n) (ι n) (hιT n) (e (n + 1)))
      (towerBasis n)
      (fun i => (surjective_of_tower n (T n) (ι n) (hιT n) (e (n + 1)) (e n) (towerBasis n i)).choose)
      (fun i => (surjective_of_tower n (T n) (ι n) (hιT n) (e (n + 1)) (e n) (towerBasis n i)).choose_spec)

/-- The transitions carry the basis at level `n + 1` to the basis at level `n`. -/
theorem T_towerBasis (n : ℕ) (i : Fin r) :
    T n (towerBasis T ι hιT e (n + 1) i) = towerBasis T ι hιT e n i := by
  rw [towerBasis, Stacks.EtaleCohomology.basisOfLift_apply]
  exact (surjective_of_tower n (T n) (ι n) (hιT n) (e (n + 1)) (e n) (towerBasis T ι hιT e n i)).choose_spec

/-- **In the tower coordinates the transitions are reduction.** -/
theorem towerBasis_equivFun_T (n : ℕ) (y : V (n + 1)) (i : Fin r) :
    (towerBasis T ι hιT e n).equivFun (T n y) i = levelCast ℓ n ((towerBasis T ι hιT e (n + 1)).equivFun y i) := by
  have hy : T n y = (towerBasis T ι hιT e n).equivFun.symm
      (fun j => levelCast ℓ n ((towerBasis T ι hιT e (n + 1)).equivFun y j)) := by
    conv_lhs => rw [← (towerBasis T ι hιT e (n + 1)).sum_equivFun y]
    rw [map_sum, Module.Basis.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul_levelCast, T_towerBasis]
  rw [hy, LinearEquiv.apply_symm_apply]

end Algebra

section Modules

variable (ℓ : ℕ) [Fact ℓ.Prime] {G : Type (u + 1)} [Group G] [TopologicalSpace G]

/-- **A tower of finite continuous modules with `ιₙ ∘ Tₙ = ℓ` and free levels is trivialized.** Given equivariant
additive `Tₙ : Mₙ₊₁ → Mₙ`, additive `ιₙ : Mₙ → Mₙ₊₁` with `ιₙ (Tₙ y) = ℓ y`, and additive isomorphisms
`Mₙ ≃+ (ℤ/ℓⁿ⁺¹)ʳ` (no compatibility in `n` asked), the `Tₙ` are onto and the lifted bases give a
`LevelTrivialization`. -/
def levelTrivialization_of_tower
    {M : ∀ n : ℕ, Stacks.GroupCohomology.FiniteTypeContinuousModule.{0, u + 1, u + 1} (ZMod (ℓ ^ (n + 1))) G}
    {r : ℕ} (T : ∀ n, (M (n + 1)).obj.obj.obj.V →+ (M n).obj.obj.obj.V)
    (hT : ∀ n (g : G) y, T n (((M (n + 1)).obj.obj.obj.ρ g).hom y) = ((M n).obj.obj.obj.ρ g).hom (T n y))
    (ι : ∀ n, (M n).obj.obj.obj.V →+ (M (n + 1)).obj.obj.obj.V) (hιT : ∀ n y, ι n (T n y) = ℓ • y)
    (e : ∀ n, (M n).obj.obj.obj.V ≃+ (Fin r → ZMod (ℓ ^ (n + 1)))) :
    LevelTrivialization ℓ M r where
  T := T
  equivariant := hT
  c n := (towerBasis (V := fun n => ((M n).obj.obj.obj.V : Type (u + 1))) T ι hιT e n).equivFun
  reduce n y i := towerBasis_equivFun_T (V := fun n => ((M n).obj.obj.obj.V : Type (u + 1))) T ι hιT e n y i

end Modules

end RH.WeilFamily
