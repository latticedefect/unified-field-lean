import Vendor.Whole.Jan01.PrimeTuples.DirCover
import Vendor.Whole.Jan01.PrimeTuples.DirInfinity
import Vendor.Whole.Jan01.PrimeTuples.DirMonodromy
import Vendor.Whole.Jan01.PrimeTuples.DirLift
import Vendor.Whole.Jan01.PrimeTuples.LineCover
import Vendor.Whole.Jan01.PrimeTuples.GenusBound
import Vendor.FLT.Theorems.Thm_AlgebraicCurve_RationalFunctionField_ord_placeInfty_X

/-!
# The genus of the cover along a direction `v`: `2 g(M) ≤ 2 m² n [M : K(t)]`, in every odd characteristic

Tom, 2027-01-01: "now do characteristic p ≤ n". Part D2 of `dag/plans/2027-01-01_prime_tuples_small_characteristic.md`.

For a finite field `k` with `char k ≠ 2`, `K = k̄`, distinct monic `gᵢ ∈ k[X]` of degree `n ≥ 2`, `v ∈ k[X]` separable of degree
`n − 1` and coprime to every `gᵢ`, and `M` the splitting field of `∏ᵢ (gᵢ(X) + t·v(X))` over `K(t)` (`dirCover`), under the Morse
conditions `hmorse` (each `gᵢ + c·v` has at most one collision of roots) and `hone` (at most one `gᵢ + c·v` is inseparable at each
`c`): `2 g(M) ≤ 2 m² n [M : K(t)]` (`RH.PrimeTuples.dir_genus_le`).

Proof. Riemann–Hurwitz over the line (`LineCover.riemannHurwitz_line`): `2g − 2 = −2N + Σ_W (e_W − 1)`, `N = [M : K(t)]`.
* **Tame, with no condition on `p` but `p ≠ 2`.** `e_W = #Stab(W)` (`LineCover.card_stabilizer_eq`). Over `∞` the stabilizer is
  trivial (`dir_stabilizer_infty`). Over a finite point an element of the stabilizer keeps the residues of the roots
  (`DirMonodromy.dir_exists_residues`), so on each block it is `1` or a transposition (`hmorse`), and `1` on every block but one
  (`hone`). So the block sign `χ(τ) = ∏ᵢ sign(τ on block i)` (`DirGenus.blockSign`, a hom to `ℤˣ`) is `−1` on every `τ ≠ 1` of the
  stabilizer, hence injective there: `e_W ≤ #ℤˣ = 2` (`DirGenus.card_stabilizer_le_two`), and `(e_W : M) ≠ 0` as `p ≠ 2`.
* **Unramified over `∞` and over the good points.** Over `∞`, `t ∉ O_W` (`ord_∞ t = −1`) and `e_W = 1`. Over `t = c` with every
  `gᵢ + c·v` separable the residues in each block are distinct and the stabilizer keeps each block, so it fixes every root:
  `e_W = 1` (`DirGenus.ramificationIndex_eq_one_of_separable`). The collisions of two blocks do not ramify.
* **The bad points.** `gᵢ + c·v` has a multiple root `ρ` only if `v(ρ) ≠ 0` (`gᵢ, v` coprime) and `c = −gᵢ(ρ)/v(ρ)` with
  `Wᵢ(ρ) = 0`, `Wᵢ = gᵢ'v − gᵢv' ≠ 0` (`DirLift.W_ne_zero`, every characteristic) of degree `≤ 2n − 2`: at most `m(2n − 2)`
  points (`DirGenus.dirBadSet`, `card_dirBadSet_le`). Over each, `Σ_{W | c} (e_W − 1) ≤ Σ_{W | c} e_W f_W = N`.
So `2g ≤ 2 − 2N + m(2n − 2) N ≤ 2 m² n N`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeTuples

open Polynomial

variable {k : Type} [Field k] [Fintype k]

namespace DirGenus

open AlgebraicCurve LineCover

attribute [local instance] placeAction

/-! ### The stabilizer of a place: trivial on the blocks gives `1` -/

omit [Fintype k] in
/-- An element of `Gal(M/K(t))` acting as `1` on every block of roots is `1`. -/
theorem eq_one_of_blockHom_eq_one {m n : ℕ} {g : Fin m → k[X]} {v : k[X]} {ρ : Fin m → Fin n → dirCover k g v}
    (hρ : ∀ i, (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) = ∏ a, (X - C (ρ i a)))
    (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2))
    (τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v)
    (h : ∀ i, DirMonodromy.blockHom hρ hρinj τ i = 1) : τ = 1 := by
  have hall : ∀ x ∈ (dirPoly k g v).rootSet (dirCover k g v), τ x = x := by
    intro x hx
    rw [mem_rootSet'] at hx
    have h' : aeval x (∏ i, dirFactor k g v i) = 0 := hx.2
    rw [map_prod] at h'
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h'
    obtain ⟨b, rfl⟩ := DirMonodromy.exists_eq_rho hρ i hi
    rw [DirMonodromy.blockHom_spec hρ hρinj τ i b, h i, Equiv.Perm.one_apply]
  have hφ := AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet (dirPoly k g v))
    (φ₁ := (τ : dirCover k g v →ₐ[RatFunc (Kbar k)] dirCover k g v))
    (φ₂ := AlgHom.id (RatFunc (Kbar k)) (dirCover k g v)) (fun x hx => hall x hx)
  exact AlgEquiv.ext fun x => DFunLike.congr_fun hφ x

/-- The block sign `χ(τ) = ∏ᵢ sign(τ on the roots of gᵢ + t·v)`, a hom `Gal(M/K(t)) → ℤˣ`. -/
def blockSign {m n : ℕ} {g : Fin m → k[X]} {v : k[X]} {ρ : Fin m → Fin n → dirCover k g v}
    (hρ : ∀ i, (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) = ∏ a, (X - C (ρ i a)))
    (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2)) :
    (dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v) →* ℤˣ :=
  ∏ i : Fin m, (Equiv.Perm.sign : Equiv.Perm (Fin n) →* ℤˣ).comp
    ((Pi.evalMonoidHom (fun _ : Fin m => Equiv.Perm (Fin n)) i).comp (DirMonodromy.blockHom hρ hρinj))

omit [Fintype k] in
theorem blockSign_apply {m n : ℕ} {g : Fin m → k[X]} {v : k[X]} {ρ : Fin m → Fin n → dirCover k g v}
    (hρ : ∀ i, (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) = ∏ a, (X - C (ρ i a)))
    (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2))
    (τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v) :
    blockSign hρ hρinj τ = ∏ i, Equiv.Perm.sign (DirMonodromy.blockHom hρ hρinj τ i) := by
  rw [blockSign, MonoidHom.finsetProd_apply]
  rfl

open Classical in
/-- **On the stabilizer of a place, the block sign is `−1` off `1`.** Over `∞` the stabilizer is trivial; over a finite point each
of its elements is `1` or one transposition on one block (`hmorse`, `hone`), so a `τ ≠ 1` in it has `χ(τ) = −1`. -/
theorem eq_one_of_blockSign_eq_one {m n : ℕ} {g : Fin m → k[X]} {v : k[X]}
    (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n) (hv : v.natDegree + 1 = n) (hvs : v.Separable)
    (hmorse : ∀ i (c : Kbar k),
      n ≤ ((g i).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).roots.toFinset.card + 1)
    (hone : ∀ (c : Kbar k) (i j : Fin m), i ≠ j →
      ((g i).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).Separable ∨
      ((g j).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).Separable)
    {ρ : Fin m → Fin n → dirCover k g v}
    (hρ : ∀ i, (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) = ∏ a, (X - C (ρ i a)))
    (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2))
    (W : Place (Kbar k) (dirCover k g v)) (τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v)
    (hτ : SemilinearAut.ofAlgAut (τ.restrictScalars (Kbar k)) • W = W) (h1 : blockSign hρ hρinj τ = 1) : τ = 1 := by
  classical
  by_cases ht : algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X ∈ W.toValuationSubring
  · obtain ⟨c, hc⟩ := DirMonodromy.dir_exists_residues g v W ht hρ hρinj τ hτ
    have hS1 : ∀ i, DirMonodromy.blockHom hρ hρinj τ i = 1 ∨ (DirMonodromy.blockHom hρ hρinj τ i).IsSwap := by
      intro i
      obtain ⟨f, hf1, hf2⟩ := hc i
      have h := hmorse i c
      rw [hf2] at h
      exact LineMonodromy.perm_eq_one_or_isSwap
        (h.trans (Nat.add_le_add_right (LineMonodromy.card_roots_le_card_image f) 1)) hf1
    have hS2 : ∀ i j, i ≠ j → DirMonodromy.blockHom hρ hρinj τ i ≠ 1 → DirMonodromy.blockHom hρ hρinj τ j = 1 := by
      intro i j hij hne
      obtain ⟨fi, hfi1, hfi2⟩ := hc i
      obtain ⟨fj, hfj1, hfj2⟩ := hc j
      rcases hone c i j hij with h | h
      · rw [hfi2, separable_prod_X_sub_C_iff] at h
        exact absurd (LineMonodromy.perm_eq_one_of_injective h hfi1) hne
      · rw [hfj2, separable_prod_X_sub_C_iff] at h
        exact LineMonodromy.perm_eq_one_of_injective h hfj1
    apply eq_one_of_blockHom_eq_one hρ hρinj τ
    intro i₀
    by_contra hi₀
    have hswap := (hS1 i₀).resolve_left hi₀
    rw [blockSign_apply, Finset.prod_eq_single i₀
      (fun j _ hj => by rw [hS2 i₀ j (Ne.symm hj) hi₀, map_one])
      (fun h => absurd (Finset.mem_univ i₀) h), hswap.sign_eq] at h1
    exact (units_ne_neg_self (1 : ℤˣ)) h1.symm
  · exact dir_stabilizer_infty g v hg hv hvs ρ hρ W ht τ hτ

open Classical in
/-- **The stabilizer of a place has order at most `2`**: the block sign is injective on it. -/
theorem card_stabilizer_le_two {m n : ℕ} {g : Fin m → k[X]} {v : k[X]}
    (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n) (hv : v.natDegree + 1 = n) (hvs : v.Separable)
    (hmorse : ∀ i (c : Kbar k),
      n ≤ ((g i).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).roots.toFinset.card + 1)
    (hone : ∀ (c : Kbar k) (i j : Fin m), i ≠ j →
      ((g i).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).Separable ∨
      ((g j).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).Separable)
    {ρ : Fin m → Fin n → dirCover k g v}
    (hρ : ∀ i, (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) = ∏ a, (X - C (ρ i a)))
    (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2))
    (W : Place (Kbar k) (dirCover k g v)) :
    Nat.card (MulAction.stabilizer (dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v) W) ≤ 2 := by
  have hinj : Function.Injective
      (fun τ : MulAction.stabilizer (dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v) W =>
        blockSign hρ hρinj τ.1) := by
    intro τ₁ τ₂ h
    have h' : blockSign hρ hρinj τ₁.1 = blockSign hρ hρinj τ₂.1 := h
    have hmem : τ₁.1 * τ₂.1⁻¹ ∈ MulAction.stabilizer (dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v) W :=
      mul_mem τ₁.2 (inv_mem τ₂.2)
    have h1 : blockSign hρ hρinj (τ₁.1 * τ₂.1⁻¹) = 1 := by
      rw [map_mul, map_inv, h', mul_inv_cancel]
    have h3 := eq_one_of_blockSign_eq_one hg hv hvs hmorse hone hρ hρinj W _
      (MulAction.mem_stabilizer_iff.mp hmem) h1
    exact Subtype.ext (mul_inv_eq_one.mp h3)
  calc _ ≤ Nat.card ℤˣ := Nat.card_le_card_of_injective _ hinj
    _ = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_units_int]

open Classical in
/-- **Tame**: `e_W ∈ {1, 2}` and `p ≠ 2`, so `(e_W : M) ≠ 0`. -/
theorem ramificationIndex_cast_ne_zero {m n : ℕ} {g : Fin m → k[X]} {v : k[X]}
    (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n) (hv : v.natDegree + 1 = n) (hvs : v.Separable)
    (hmorse : ∀ i (c : Kbar k),
      n ≤ ((g i).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).roots.toFinset.card + 1)
    (hone : ∀ (c : Kbar k) (i j : Fin m), i ≠ j →
      ((g i).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).Separable ∨
      ((g j).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).Separable)
    (h2 : ringChar k ≠ 2) {ρ : Fin m → Fin n → dirCover k g v}
    (hρ : ∀ i, (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) = ∏ a, (X - C (ρ i a)))
    (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2))
    [IsGalois (RatFunc (Kbar k)) (dirCover k g v)] [IsCurveOver (Kbar k) (dirCover k g v)]
    (W : Place (Kbar k) (dirCover k g v)) :
    ((W.ramificationIndex (RatFunc (Kbar k)) : ℕ) : dirCover k g v) ≠ 0 := by
  have hle : W.ramificationIndex (RatFunc (Kbar k)) ≤ 2 := by
    rw [← card_stabilizer_eq (K := Kbar k) (E := RatFunc (Kbar k)) W (IsCurveOver.deg_eq_one_of_isAlgClosed W)]
    exact card_stabilizer_le_two hg hv hvs hmorse hone hρ hρinj W
  have hpos := W.ramificationIndex_pos (F := RatFunc (Kbar k))
  have h2k : (2 : k) ≠ 0 := Ring.two_ne_zero h2
  have h2M : (2 : dirCover k g v) ≠ 0 := by
    intro h0
    apply h2k
    apply ((algebraMap (Kbar k) (dirCover k g v)).comp (algebraMap k (Kbar k))).injective
    rw [map_ofNat, map_zero]
    exact h0
  obtain h | h : W.ramificationIndex (RatFunc (Kbar k)) = 1 ∨ W.ramificationIndex (RatFunc (Kbar k)) = 2 := by
    omega
  · rw [h, Nat.cast_one]
    exact one_ne_zero
  · rw [h, Nat.cast_ofNat]
    exact h2M

omit [Fintype k] in
/-- `e_W = 1` when the stabilizer of `W` is trivial. -/
theorem ramificationIndex_eq_one_of_forall {m : ℕ} {g : Fin m → k[X]} {v : k[X]}
    [IsGalois (RatFunc (Kbar k)) (dirCover k g v)] [IsCurveOver (Kbar k) (dirCover k g v)]
    (W : Place (Kbar k) (dirCover k g v))
    (h : ∀ τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v,
      SemilinearAut.ofAlgAut (τ.restrictScalars (Kbar k)) • W = W → τ = 1) :
    W.ramificationIndex (RatFunc (Kbar k)) = 1 := by
  rw [← card_stabilizer_eq (K := Kbar k) (E := RatFunc (Kbar k)) W
    (IsCurveOver.deg_eq_one_of_isAlgClosed W), Subgroup.card_eq_one, Subgroup.eq_bot_iff_forall]
  intro σ hσ
  exact h σ (MulAction.mem_stabilizer_iff.mp hσ)

/-! ### Over the good points -/

omit [Fintype k] in
/-- **The residues at a place over `t = c`**, with the `c` of `W|_{K(t)} = (t = c)`: the residues `f a` of the roots of block `i`
satisfy `gᵢ + c·v = ∏ₐ (X − f a)` and are kept by the stabilizer (`DirMonodromy.dir_exists_residues`, with `c` given). -/
theorem residues_of_restrict_eq {m n : ℕ} (g : Fin m → k[X]) (v : k[X]) (W : Place (Kbar k) (dirCover k g v)) (c : Kbar k)
    (hW : W.restrict (RatFunc (Kbar k)) = RationalFunctionField.placeOfPoint (Kbar k) c)
    {ρ : Fin m → Fin n → dirCover k g v}
    (hρ : ∀ i, (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) = ∏ a, (X - C (ρ i a)))
    (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2))
    (τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v)
    (hτ : SemilinearAut.ofAlgAut (τ.restrictScalars (Kbar k)) • W = W) (i : Fin m) :
    ∃ f : Fin n → Kbar k, (∀ a, f (DirMonodromy.blockHom hρ hρinj τ i a) = f a) ∧
      (g i).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k)) = ∏ a, (X - C (f a)) := by
  obtain ⟨ht, hc⟩ := GenusBound.residue_X_of_restrict_eq W c hW
  have hrat : W.IsRational := Place.isRational_of_isAlgClosed W
  have mem : ∀ a, ρ i a ∈ W.toValuationSubring := fun a => DirMonodromy.dir_root_mem g v W ht hρ i a
  have hf : ∀ a, ∃ x : Kbar k, algebraMap (Kbar k) W.ResidueField x =
      IsLocalRing.residue W.toValuationSubring ⟨ρ i a, mem a⟩ := fun a => hrat _
  choose f hf using hf
  refine ⟨f, fun a => ?_, ?_⟩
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
/-- **Unramified over the good points.** Over `t = c` with every `gᵢ + c·v` separable, `e_W = 1`: the stabilizer keeps each
block and the residues, which are distinct in each block. -/
theorem ramificationIndex_eq_one_of_separable {m n : ℕ} (g : Fin m → k[X]) (v : k[X])
    {ρ : Fin m → Fin n → dirCover k g v}
    (hρ : ∀ i, (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) = ∏ a, (X - C (ρ i a)))
    (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2))
    [IsGalois (RatFunc (Kbar k)) (dirCover k g v)] [IsCurveOver (Kbar k) (dirCover k g v)]
    (W : Place (Kbar k) (dirCover k g v)) (c : Kbar k)
    (hW : W.restrict (RatFunc (Kbar k)) = RationalFunctionField.placeOfPoint (Kbar k) c)
    (hsep : ∀ i, ((g i).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).Separable) :
    W.ramificationIndex (RatFunc (Kbar k)) = 1 := by
  refine ramificationIndex_eq_one_of_forall W fun τ hτ => ?_
  apply eq_one_of_blockHom_eq_one hρ hρinj τ
  intro i
  obtain ⟨f, hf1, hf2⟩ := residues_of_restrict_eq g v W c hW hρ hρinj τ hτ i
  have h := hsep i
  rw [hf2, separable_prod_X_sub_C_iff] at h
  exact LineMonodromy.perm_eq_one_of_injective h hf1

/-! ### The bad points: `c = −gᵢ(ρ)/v(ρ)` with `Wᵢ(ρ) = 0`, `Wᵢ = gᵢ'v − gᵢv'` -/

open Classical in
/-- The points `c = −gᵢ(ρ)/v(ρ)`, `ρ` a root of `Wᵢ = gᵢ'v − gᵢv'`: where some `gᵢ + c·v` can be inseparable. -/
def dirBadSet {m : ℕ} (g : Fin m → k[X]) (v : k[X]) : Finset (Kbar k) :=
  Finset.univ.biUnion fun i =>
    (derivative ((g i).map (algebraMap k (Kbar k))) * v.map (algebraMap k (Kbar k)) -
      (g i).map (algebraMap k (Kbar k)) * derivative (v.map (algebraMap k (Kbar k)))).roots.toFinset.image
    fun ρ => -((g i).map (algebraMap k (Kbar k))).eval ρ / (v.map (algebraMap k (Kbar k))).eval ρ

/-- `deg (G'V − GV') ≤ 2n − 2` when `deg G = n ≥ 2` and `deg V = n − 1`. -/
theorem natDegree_W_le {L : Type*} [Field L] {n : ℕ} (hn : 2 ≤ n) {G V : L[X]} (hG : G.natDegree = n)
    (hV : V.natDegree + 1 = n) : (derivative G * V - G * derivative V).natDegree ≤ 2 * n - 2 := by
  have h1 : (derivative G * V).natDegree ≤ 2 * n - 2 := by
    calc _ ≤ (derivative G).natDegree + V.natDegree := natDegree_mul_le
      _ ≤ (G.natDegree - 1) + V.natDegree := Nat.add_le_add_right (natDegree_derivative_le G) _
      _ ≤ 2 * n - 2 := by omega
  have h2 : (G * derivative V).natDegree ≤ 2 * n - 2 := by
    calc _ ≤ G.natDegree + (derivative V).natDegree := natDegree_mul_le
      _ ≤ G.natDegree + (V.natDegree - 1) := Nat.add_le_add_left (natDegree_derivative_le V) _
      _ ≤ 2 * n - 2 := by omega
  exact (natDegree_sub_le _ _).trans (max_le h1 h2)

omit [Fintype k] in
/-- `gᵢ + c·v` inseparable ⇒ `c ∈ dirBadSet`: at a common root `ρ` of `gᵢ + c·v` and `gᵢ' + c·v'`, `v(ρ) ≠ 0` (`gᵢ, v` coprime),
`Wᵢ(ρ) = 0` and `c = −gᵢ(ρ)/v(ρ)`. -/
theorem mem_dirBadSet_of_not_separable {m n : ℕ} (g : Fin m → k[X]) (v : k[X])
    (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n) (hv : v.natDegree + 1 = n) (hcop : ∀ i, IsCoprime (g i) v)
    (c : Kbar k) (i : Fin m)
    (h : ¬ ((g i).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).Separable) :
    c ∈ dirBadSet g v := by
  classical
  unfold dirBadSet
  rw [Finset.mem_biUnion]
  refine ⟨i, Finset.mem_univ _, ?_⟩
  rw [Finset.mem_image]
  set G := (g i).map (algebraMap k (Kbar k)) with hG
  set V := v.map (algebraMap k (Kbar k)) with hV
  have hGV : IsCoprime G V := (isCoprime_map _).mpr (hcop i)
  have hGd : G.natDegree = V.natDegree + 1 := by
    rw [hG, hV, natDegree_map, natDegree_map, (hg i).2, hv]
  have hV0 : V ≠ 0 := by
    intro h0
    rw [h0, isCoprime_zero_right] at hGV
    have := natDegree_eq_zero_of_isUnit hGV
    omega
  have hWne : derivative G * V - G * derivative V ≠ 0 := DirLift.W_ne_zero ((hg i).1.map _) hGd hV0
  rw [Polynomial.separable_def, derivative_add, derivative_C_mul,
    Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := Kbar k) (K := Kbar k)] at h
  push Not at h
  obtain ⟨β, h1, h2⟩ := h
  simp only [coe_aeval_eq_eval, eval_add, eval_mul, eval_C] at h1 h2
  have hVβ : V.eval β ≠ 0 := by
    intro h0
    rw [h0, mul_zero, add_zero] at h1
    exact FrobeniusLift.not_isCoprime_of_common_root h1 h0 hGV
  refine ⟨β, ?_, ?_⟩
  · rw [Multiset.mem_toFinset, mem_roots hWne, IsRoot.def, eval_sub, eval_mul, eval_mul]
    linear_combination V.eval β * h2 - (derivative V).eval β * h1
  · rw [div_eq_iff hVβ]
    linear_combination -h1

omit [Fintype k] in
/-- `#dirBadSet ≤ m (2n − 2)`. -/
theorem card_dirBadSet_le {m n : ℕ} (hn : 2 ≤ n) (g : Fin m → k[X]) (v : k[X])
    (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n) (hv : v.natDegree + 1 = n) :
    (dirBadSet g v).card ≤ m * (2 * n - 2) := by
  classical
  unfold dirBadSet
  calc _ ≤ ∑ i : Fin m, ((derivative ((g i).map (algebraMap k (Kbar k))) * v.map (algebraMap k (Kbar k)) -
          (g i).map (algebraMap k (Kbar k)) * derivative (v.map (algebraMap k (Kbar k)))).roots.toFinset.image
          fun ρ => -((g i).map (algebraMap k (Kbar k))).eval ρ / (v.map (algebraMap k (Kbar k))).eval ρ).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin m, (2 * n - 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc _ ≤ _ := Finset.card_image_le
          _ ≤ _ := Multiset.toFinset_card_le _
          _ ≤ _ := card_roots' _
          _ ≤ 2 * n - 2 := natDegree_W_le hn (by rw [(hg i).1.natDegree_map, (hg i).2])
              (by rw [natDegree_map, hv])
    _ = m * (2 * n - 2) := by simp

end DirGenus

open AlgebraicCurve LineCover DirGenus

open Classical in
/-- **The genus of the cover along a direction `v`, in every odd characteristic.** For a finite field `k` with `char k ≠ 2`,
distinct monic `gᵢ ∈ k[X]` of degree `n ≥ 2`, `v ∈ k[X]` separable of degree `n − 1` and coprime to every `gᵢ`, with each
`gᵢ + c·v` having at most one collision of roots (`hmorse`) and at most one `gᵢ + c·v` inseparable at each `c` (`hone`), the
splitting field `M` of `∏ᵢ (gᵢ + t·v)` over `k̄(t)` has `2 g(M) ≤ 2 m² n [M : k̄(t)]`: tame because every inertia group has order
`≤ 2` and `p ≠ 2`, unramified over `∞`, and ramified only over the `≤ m(2n − 2)` values `−gᵢ(ρ)/v(ρ)`, `(gᵢ'v − gᵢv')(ρ) = 0`. -/
theorem dir_genus_le {m n : ℕ} (hn : 2 ≤ n) (g : Fin m → k[X]) (v : k[X])
    (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n) (hv : v.natDegree + 1 = n) (hvs : v.Separable)
    (hcop : ∀ i, IsCoprime (g i) v) (hinj : Function.Injective g) (h2 : ringChar k ≠ 2)
    [IsGalois (RatFunc (Kbar k)) (dirCover k g v)] [AlgebraicCurve.IsCurveOver (Kbar k) (dirCover k g v)]
    (hfg : ∃ s : Finset (dirCover k g v), IntermediateField.adjoin (Kbar k) (s : Set (dirCover k g v)) = ⊤)
    (hmorse : ∀ i (c : Kbar k),
      n ≤ ((g i).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).roots.toFinset.card + 1)
    (hone : ∀ (c : Kbar k) (i j : Fin m), i ≠ j →
      ((g i).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).Separable ∨
      ((g j).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).Separable) :
    2 * AlgebraicCurve.genusFF (Kbar k) (dirCover k g v) ≤
      2 * m ^ 2 * n * Module.finrank (RatFunc (Kbar k)) (dirCover k g v) := by
  classical
  obtain ⟨ρ, hρ, hρinj⟩ := dir_exists_roots g v hg hv hcop hinj
  set N := Module.finrank (RatFunc (Kbar k)) (dirCover k g v) with hN
  -- tame: every inertia group has order `≤ 2`, and `p ≠ 2`
  have htame : ∀ W : Place (Kbar k) (dirCover k g v),
      ((W.ramificationIndex (RatFunc (Kbar k)) : ℕ) : dirCover k g v) ≠ 0 :=
    fun W => ramificationIndex_cast_ne_zero hg hv hvs hmorse hone h2 hρ hρinj W
  have hRH := riemannHurwitz_line (Kbar k) (dirCover k g v) htame
  rw [← hN] at hRH
  -- the ramification sits over the bad points
  set Bad : Finset (Place (Kbar k) (RatFunc (Kbar k))) :=
    (dirBadSet g v).image (RationalFunctionField.placeOfPoint (Kbar k)) with hBaddef
  have hsupp : Function.support (fun W : Place (Kbar k) (dirCover k g v) =>
      ((W.ramificationIndex (RatFunc (Kbar k)) : ℤ) - 1) * (W.deg : ℤ)) ⊆
      ↑(Bad.biUnion fun P => P.fiber (dirCover k g v)) := by
    intro W hW
    rw [Function.mem_support] at hW
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨W.restrict (RatFunc (Kbar k)), ?_, Place.restrict_mem_fiber W⟩
    rcases P2M.Dup.AlgebraicCurve.RationalFunctionField.eq_placeOfPoint_or_eq_placeInfty (Kbar k)
      (W.restrict (RatFunc (Kbar k))) with ⟨c, hc⟩ | hc
    · by_cases hcB : c ∈ dirBadSet g v
      · rw [hc]
        exact Finset.mem_image_of_mem _ hcB
      · exfalso
        apply hW
        have hsep : ∀ i, ((g i).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).Separable := by
          intro i
          by_contra hns
          exact hcB (mem_dirBadSet_of_not_separable g v hg hv hcop c i hns)
        rw [ramificationIndex_eq_one_of_separable g v hρ hρinj W c hc hsep]
        simp
    · -- over `∞`: `ord_W t = e · ord_∞ t = −e < 0`, so `t ∉ O_W`, and the stabilizer is trivial
      exfalso
      apply hW
      have hX : algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X ∉ W.toValuationSubring := by
        intro hmem
        have ht0 : algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X ≠ 0 :=
          (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
        have h1 := (P2M.Dup.AlgebraicCurve.Place.mem_iff_ord_nonneg W ht0).mp hmem
        rw [W.ord_restrict, hc, RationalFunctionField.ord_placeInfty_X] at h1
        have hpos : (0 : ℤ) < (W.ramificationIndex (RatFunc (Kbar k)) : ℤ) := by
          exact_mod_cast W.ramificationIndex_pos (F := RatFunc (Kbar k))
        linarith
      rw [ramificationIndex_eq_one_of_forall W fun τ hτ => dir_stabilizer_infty g v hg hv hvs ρ hρ W hX τ hτ]
      simp
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hRH
  have hdisj : (↑Bad : Set (Place (Kbar k) (RatFunc (Kbar k)))).PairwiseDisjoint
      (fun P => P.fiber (dirCover k g v)) := by
    intro P _ P' _ hPP'
    rw [Function.onFun, Finset.disjoint_left]
    intro W hW hW'
    exact hPP' ((Place.mem_fiber.mp hW).symm.trans (Place.mem_fiber.mp hW'))
  rw [Finset.sum_biUnion hdisj] at hRH
  have hdeg : ∀ W : Place (Kbar k) (dirCover k g v), W.deg = 1 :=
    IsCurveOver.deg_eq_one_of_isAlgClosed
  have hfib : ∀ P : Place (Kbar k) (RatFunc (Kbar k)),
      ∑ W ∈ P.fiber (dirCover k g v),
        ((W.ramificationIndex (RatFunc (Kbar k)) : ℤ) - 1) * (W.deg : ℤ) ≤ N := by
    intro P
    rw [hN, ← Place.sum_ramificationIndex_mul_inertiaDeg (K := Kbar k) (F := RatFunc (Kbar k))
      (F' := dirCover k g v) P]
    apply Finset.sum_le_sum
    intro W _
    rw [hdeg W, inertiaDeg_eq_one_of_deg_eq_one W (hdeg W)]
    push_cast
    linarith
  have hsumle : ∑ P ∈ Bad, ∑ W ∈ P.fiber (dirCover k g v),
      ((W.ramificationIndex (RatFunc (Kbar k)) : ℤ) - 1) * (W.deg : ℤ) ≤ (Bad.card : ℤ) * N := by
    calc _ ≤ ∑ _P ∈ Bad, (N : ℤ) := Finset.sum_le_sum fun P _ => hfib P
      _ = (Bad.card : ℤ) * N := by rw [Finset.sum_const, nsmul_eq_mul]
  have hBad : Bad.card ≤ 2 * m ^ 2 * n := by
    have h1 : Bad.card ≤ (dirBadSet g v).card := Finset.card_image_le
    have h3 := card_dirBadSet_le hn g v hg hv
    have h4 : m * (2 * n - 2) ≤ 2 * m ^ 2 * n := by
      calc m * (2 * n - 2) ≤ m * (2 * n) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = 2 * n * m := by ring
        _ ≤ 2 * n * m ^ 2 := by
            apply Nat.mul_le_mul_left
            rcases Nat.eq_zero_or_pos m with h | h
            · simp [h]
            · exact Nat.le_self_pow (by norm_num) m
        _ = 2 * m ^ 2 * n := by ring
    omega
  have hN1 : 1 ≤ N := Module.finrank_pos
  have hb : (Bad.card : ℤ) * N ≤ ((2 * m ^ 2 * n : ℕ) : ℤ) * N := by
    exact_mod_cast Nat.mul_le_mul_right N hBad
  have hN1' : (1 : ℤ) ≤ N := by exact_mod_cast hN1
  have hfinal : ((2 * AlgebraicCurve.genusFF (Kbar k) (dirCover k g v) : ℕ) : ℤ) ≤
      ((2 * m ^ 2 * n : ℕ) : ℤ) * N := by
    push_cast at hb ⊢
    linarith [hRH, hsumle, hb, hN1']
  exact_mod_cast hfinal

end RH.PrimeTuples

#print axioms RH.PrimeTuples.dir_genus_le
