import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Restrict
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
import AlpogeZeros.P.M82827
import Vendor.Whole.Dec25.PictureJoins.PlaneWidth
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global

/-!
# The map from OpenAI's price to Alpöge's price

Two proof engines run on a price for tensors placed at points.

- **OpenAI** (`OAI.NumberTheory.ExtendedRiemannHypothesis.Price`, `ColdPrice`): a price `val L T` of a tensor `T` on a
  format with a layout `L`, which tells for each site which coordinates live there. Its sum rule is the exact soft maximum
  (`direct`), its contraction rule is monotonicity under pure kernels (`mono_kernel`), and a cold price is homogeneous
  under scaling the plane (`hom`).
- **Alpöge** (`w357961.v412880`, `w357961.Flat`): a real price `val x` of a placed tensor `x`, a tensor with one
  alphabet per leg and one point per leg, with six axioms (`zero`, `mono`, `mul`, `push`, `add`, `w995867`); a flat price
  also has the distance condition `d p q = dist p q`.

A placed tensor of Alpöge's is a layout of OpenAI's: leg `v` with alphabet `X v` sits at the site `y v`
(`legLayout`). This file proves that OpenAI's price, read through that dictionary, satisfies each of Alpöge's axioms:

- for every OpenAI price `P : Price W (trivAV ℚ)` on any site type, `toV412880 P` is an Alpöge price on that site type;
- for every OpenAI cold price `H : ColdPrice ℚ`, `toFlat H` is an Alpöge flat price, and it is homogeneous in position
  (`toFlat_homogeneous`);
- OpenAI's existence theorem `ColdPrice.exists_pf` then gives a homogeneous Alpöge flat price
  (`exists_flat_homogeneous_of_openai`), and the same holds from a cold price over any field of characteristic zero,
  restricted to `ℚ` (`toFlatOf`).

On the shared tensor the map charges the Gaussian width of OpenAI times the log of the alphabet size
(`toFlat_val_shared`), which is Alpöge's angular width `w844658` by `width_eq_w844658` (`toFlat_val_shared_eq_w844658`).

The map goes this way because OpenAI's sum rule is the exact LogSumExp law and Alpöge's is the weaker bound "maximum plus
the price of the shared bit" (`Price.val_add_le` gives it).
-/

set_option autoImplicit false

noncomputable section

namespace RH.PictureJoins

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Finset

variable {Q : Type} {W : Finset Q → ℝ}

/-- The layout of an Alpöge placed tensor: leg `v`, with alphabet `X v`, sits at the site `y v`. -/
def legLayout (x : w357961.w048932 Q) : Layout Q (∀ v, x.X v) :=
  Layout.pi fun v => Layout.atom (x.y v) (x.X v)

/-- OpenAI's real price of an Alpöge placed tensor, through `legLayout`. -/
def priceVal (P : Price W (trivAV ℚ)) (x : w357961.w048932 Q) : ℝ :=
  P.real (legLayout x) x.T

/-- A price bound on `WithBot ℝ` gives the bound on real prices, when the smaller tensor is not zero. -/
lemma real_le_real_of_val_le {X Y : Type} [Finite X] [Finite Y] (P : Price W (trivAV ℚ))
    {L : Layout Q X} {M : Layout Q Y} {T : X → ℚ} {U : Y → ℚ} (hU : U ≠ 0)
    (h : P.val M U ≤ P.val L T) : P.real M U ≤ P.real L T := by
  have hT : T ≠ 0 := by
    rintro rfl
    rw [FlexPrice.val_zero] at h
    exact hU (P.val_eq_bot.mp (le_bot_iff.mp h))
  rw [P.val_eq_real M hU, P.val_eq_real L hT] at h
  exact WithBot.coe_le_coe.mp h

/-- The support of a leg layout lies in the set of points of the legs. -/
lemma supp_legs [DecidableEq Q] {V : Type} [Fintype V] (y : V → Q) (X : V → Type) :
    (Layout.pi fun v => Layout.atom (y v) (X v)).supp ⊆ ↑(univ.image y) := by
  rintro s ⟨a, b, hab⟩
  by_contra hs
  apply hab
  intro v hv
  exact (hs (by rw [hv]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem y (Finset.mem_univ v)))).elim

/-- Alpöge's `zero`: the zero tensor costs `0`. -/
theorem priceVal_zero (P : Price W (trivAV ℚ)) {V : Type} {X : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (y : V → Q) :
    priceVal P (w357961.w156992 (0 : (∀ v, X v) → ℚ) y) = 0 :=
  P.real_zero _

/-- Alpöge's `mono`: a local contraction by rational matrices does not raise the price. From OpenAI's
`val_le_of_res`: the kernel `∏ v, A v (x v) (t v)` is pure, a product of factors each living at one site. -/
theorem priceVal_mono (P : Price W (trivAV ℚ)) {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → Q)
    (h : w357961.v949032 S T) (hS : S ≠ 0) :
    priceVal P (w357961.w156992 S y) ≤ priceVal P (w357961.w156992 T y) := by
  obtain ⟨A, hA⟩ := h
  show P.real (Layout.pi fun v => Layout.atom (y v) (X v)) S ≤
    P.real (Layout.pi fun v => Layout.atom (y v) (Y v)) T
  refine real_le_real_of_val_le P hS (FlexPrice.val_le_of_res P.toFlexPrice ?_)
  rw [Layout.res_iff]
  refine ⟨fun p => ∏ v, A v (p.2 v) (p.1 v), ?_, fun x => ?_⟩
  · refine Layout.pure_prod (T := fun v (p : (∀ v, Y v) × (∀ v, X v)) => A v (p.2 v) (p.1 v)) fun v _ => Layout.At.pure (s := y v) ?_
    intro p q hpq
    have h1 : p.1 v = q.1 v := hpq.1 v rfl
    have h2 : p.2 v = q.2 v := hpq.2 v rfl
    show A v (p.2 v) (p.1 v) = A v (q.2 v) (q.1 v)
    rw [h1, h2]
  · rw [hA x, w357961.w488702]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- The format of a product of two placed tensors with the same legs. -/
def prodEquiv {V : Type} (X Y : V → Type) : (∀ v, X v × Y v) ≃ (∀ v, X v) × (∀ v, Y v) where
  toFun z := (fun v => (z v).1, fun v => (z v).2)
  invFun p v := (p.1 v, p.2 v)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Alpöge's `mul`: the price of a product of nonzero tensors on the same legs is the sum. From OpenAI's `val_equiv`
and `real_tmul`. -/
theorem priceVal_mul (P : Price W (trivAV ℚ)) {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → Q)
    (hS : S ≠ 0) (hT : T ≠ 0) :
    priceVal P (w357961.w156992 (w357961.w595371 S T) y) =
      priceVal P (w357961.w156992 S y) + priceVal P (w357961.w156992 T y) := by
  have he : (Layout.pi fun v => Layout.atom (y v) (X v × Y v)).Local
      ((Layout.pi fun v => Layout.atom (y v) (X v)).prod (Layout.pi fun v => Layout.atom (y v) (Y v)))
      (prodEquiv X Y) :=
    fun _ _ _ h => ⟨fun v hv => congrArg Prod.fst (h v hv), fun v hv => congrArg Prod.snd (h v hv)⟩
  have h := P.val_equiv (prodEquiv X Y) he (T := w357961.w595371 S T) (U := tmul S T) (fun _ => rfl)
  have h' : priceVal P (w357961.w156992 (w357961.w595371 S T) y) =
      P.real ((Layout.pi fun v => Layout.atom (y v) (X v)).prod (Layout.pi fun v => Layout.atom (y v) (Y v)))
        (tmul S T) :=
    congrArg (WithBot.unbotD 0) h
  rw [h', P.real_tmul _ _ hS hT]
  rfl

/-- Alpöge's `push`: regrouping legs along a map `h : V → V'` does not change the price. From OpenAI's
`val_le_of_pull`, once each way. -/
theorem priceVal_push (P : Price W (trivAV ℚ)) {V V' : Type} {X : V → Type} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X v)] (h : V → V') (T : (∀ v, X v) → ℚ) (y : V' → Q)
    (hT : T ≠ 0) :
    priceVal P (w357961.w156992 (w357961.push h T) y) = priceVal P (w357961.w156992 T (y ∘ h)) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.mp hT
  have hπ : (Layout.pi fun v' => Layout.atom (y v') (∀ v, X v)).Local
      (Layout.pi fun v => Layout.atom (y (h v)) (X v)) (fun z v => z (h v) v) :=
    fun _ _ _ hz v hv => congrFun (hz (h v) hv) v
  have hσ : (Layout.pi fun v => Layout.atom (y (h v)) (X v)).Local
      (Layout.pi fun v' => Layout.atom (y v') (∀ v, X v))
      (fun x v' v => if h v = v' then x v else x₀ v) := by
    intro s x x' hx v' hv'
    funext v
    by_cases hv : h v = v'
    · simp only [if_pos hv]
      exact hx v (by rw [hv]; exact hv')
    · simp only [if_neg hv]
  have h1 := P.val_le_of_pull hπ (T := T) (U := w357961.push h T) (fun _ => rfl)
  have h2 := P.val_le_of_pull hσ (T := w357961.push h T) (U := T)
    (fun x => by simp [w357961.push])
  exact congrArg (WithBot.unbotD 0) (le_antisymm h1 h2)

/-- Alpöge's `w995867`: when all legs sit at one point (or there are no legs), every tensor costs `0`. The tensor is then
pure, and OpenAI's `val_pure_le_zero` and `val_nonneg` pin its price at `0`. -/
theorem priceVal_onePoint (P : Price W (trivAV ℚ)) {V : Type} {X : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ) (y : V → Q) (hy : ∀ u v, y u = y v) :
    priceVal P (w357961.w156992 T y) = 0 := by
  by_cases hT : T = 0
  · subst hT
    exact P.real_zero _
  have hpure : (Layout.pi fun v => Layout.atom (y v) (X v)).Pure T := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hT
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
    · exact (Layout.pure_const _ (T a)).congr fun x => congrArg T (funext fun v => isEmptyElim v)
    · exact Layout.At.pure (s := y v₀) fun x x' hx => congrArg T (funext fun v => hx v (hy v₀ v))
  have hle := FlexPrice.val_pure_le_zero P.toFlexPrice hpure (fun _ => trivAV_le_one _)
  have hge := FlexPrice.val_nonneg P.toFlexPrice (Layout.pi fun v => Layout.atom (y v) (X v)) hT
  have h0 : P.val (Layout.pi fun v => Layout.atom (y v) (X v)) T = 0 := le_antisymm hle hge
  show (P.val (Layout.pi fun v => Layout.atom (y v) (X v)) T).unbotD 0 = 0
  rw [h0]
  rfl

/-- The price of Alpöge's shared tensor (one letter of `M` read at every leg) is the width of the points times
`log |M|`. From OpenAI's `val_shared`. -/
theorem priceVal_shared (P : Price W (trivAV ℚ)) [DecidableEq Q] {V : Type} [Fintype V] [DecidableEq V]
    [Nonempty V] (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (y : V → Q) :
    priceVal P (w357961.w156992 (w357961.w472680 (A := M) (univ : Finset V)) y) =
      W (univ.image y) * Real.log (Fintype.card M) := by
  have hT : w357961.w472680 (A := M) (univ : Finset V) = shared V M ℚ := by
    funext z
    unfold w357961.w472680 shared
    by_cases h : ∀ i j, z i = z j
    · rw [if_pos (fun u _ v _ => h u v), if_pos h]
    · rw [if_neg (fun h' => h fun u v => h' u (mem_univ u) v (mem_univ v)), if_neg h]
  have h := P.val_shared y M
  rw [← hT, Nat.card_eq_fintype_card] at h
  have h' := congrArg (WithBot.unbotD (0 : ℝ)) h
  rw [WithBot.unbotD_coe] at h'
  exact h'

/-- Alpöge's `add`: the price of a sum is at most the larger price plus the price of the shared bit. From OpenAI's
`val_add_le` and `val_shared`. -/
theorem priceVal_add (P : Price W (trivAV ℚ)) {V : Type} {X : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (S T : (∀ v, X v) → ℚ) (y : V → Q) (hS : S ≠ 0) (hT : T ≠ 0) (hST : S + T ≠ 0) :
    priceVal P (w357961.w156992 (S + T) y) ≤
      max (priceVal P (w357961.w156992 S y)) (priceVal P (w357961.w156992 T y)) +
        priceVal P (w357961.w156992 (w357961.w472680 (A := Bool) (univ : Finset V)) y) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have hy : ∀ u v : V, y u = y v := fun u => isEmptyElim u
    rw [priceVal_onePoint P (S + T) y hy, priceVal_onePoint P S y hy, priceVal_onePoint P T y hy,
      priceVal_onePoint P (w357961.w472680 (A := Bool) (univ : Finset V)) y hy]
    simp
  · rw [priceVal_shared P Bool y, Fintype.card_bool]
    have hs : (univ.image y).Nonempty := univ_nonempty.image y
    have h := P.val_add_le hs (supp_legs y X) S T
    rw [P.val_eq_real _ hST, P.val_eq_real _ hS, P.val_eq_real _ hT, ← WithBot.coe_max, ← WithBot.coe_add,
      WithBot.coe_le_coe] at h
    exact_mod_cast h

/-- **Every OpenAI price over `ℚ` is an Alpöge price**, on any site type: Alpöge's six axioms from OpenAI's. -/
def toV412880 (P : Price W (trivAV ℚ)) : w357961.v412880 Q where
  val := priceVal P
  zero := priceVal_zero P
  mono := priceVal_mono P
  mul := priceVal_mul P
  push := priceVal_push P
  add := priceVal_add P
  w995867 := priceVal_onePoint P

theorem toV412880_val (P : Price W (trivAV ℚ)) (x : w357961.w048932 Q) :
    (toV412880 P).val x = P.real (legLayout x) x.T := rfl

/-- The points of `![p, q]`. -/
lemma image_pair [DecidableEq Q] (p q : Q) : (univ : Finset (Fin 2)).image ![p, q] = {p, q} := by
  ext r
  simp only [mem_image, mem_univ, true_and, Fin.exists_fin_two, mem_insert, mem_singleton]
  exact ⟨fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),
    fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩

/-- Alpöge's distance of the price `toV412880 P` is OpenAI's width of the pair. -/
theorem toV412880_d (P : Price W (trivAV ℚ)) [DecidableEq Q] (p q : Q) :
    (toV412880 P).d p q = W {p, q} := by
  show priceVal P (w357961.w156992 (w357961.w472680 (A := Bool) (univ : Finset (Fin 2))) ![p, q]) /
    Real.log 2 = _
  rw [priceVal_shared P Bool, Fintype.card_bool, Nat.cast_ofNat,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne', image_pair]

/-- **Every OpenAI cold price over `ℚ` is an Alpöge flat price.** The distance condition is OpenAI's
`width_pair`: the Gaussian width of two points is their distance. -/
def toFlat (H : ColdPrice ℚ) : w357961.Flat :=
  ⟨toV412880 H.toPrice, fun p q => by
    classical
    rw [toV412880_d]
    convert Flat.Cap.width_pair p q⟩

theorem toFlat_val (H : ColdPrice ℚ) (x : w357961.w048932 (EuclideanSpace ℝ (Fin 2))) :
    (toFlat H).val x = H.real (legLayout x) x.T := rfl

/-- Scaling the points of a leg layout by `t` is OpenAI's `Layout.map (t • ·)`. -/
lemma legLayout_smul (x : w357961.w048932 (EuclideanSpace ℝ (Fin 2))) (t : ℝ) :
    (Layout.pi fun v => Layout.atom (t • x.y v) (x.X v)) = (legLayout x).map (t • ·) := by
  ext s a b
  simp only [legLayout, Layout.rel_pi, Layout.rel_atom, Layout.rel_map]
  constructor
  · intro h s' hs' v hv
    exact h v (by rw [← hs', hv])
  · intro h v hv
    exact h (x.y v) hv.symm v rfl

/-- **The flat price of an OpenAI cold price is homogeneous in position** (Alpöge's `w735106`): from OpenAI's `hom`
for `t > 0`, and from `w995867` for `t = 0`, where all points meet. -/
theorem toFlat_homogeneous (H : ColdPrice ℚ) : (toFlat H).w735106 := by
  intro x t ht
  rcases ht.lt_or_eq with ht | rfl
  · show H.real (Layout.pi fun v => Layout.atom (t • x.y v) (x.X v)) x.T = t * H.real (legLayout x) x.T
    rw [legLayout_smul]
    by_cases hT : x.T = 0
    · rw [hT, FlexPrice.real_zero, FlexPrice.real_zero, mul_zero]
    · have h2 : H.val ((legLayout x).map (t • ·)) x.T = ↑(t * H.real (legLayout x) x.T) := by
        rw [H.hom (legLayout x) x.T ht, H.val_eq_real _ hT, scaleBot_coe]
      exact (congrArg (WithBot.unbotD 0) h2).trans (WithBot.unbotD_coe _ _)
  · rw [zero_mul]
    exact priceVal_onePoint H.toPrice x.T (fun v => (0 : ℝ) • x.y v) (fun u v => by simp)

/-- The map on Alpöge's shared tensor: the Gaussian width of the points times `log |M|`, from OpenAI's `val_shared`. -/
theorem toFlat_val_shared (H : ColdPrice ℚ) {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (M : Type)
    [Fintype M] [DecidableEq M] [Nonempty M] [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (y : V → EuclideanSpace ℝ (Fin 2)) :
    (toFlat H).val (w357961.w156992 (w357961.w472680 (A := M) (univ : Finset V)) y) =
      Flat.width (univ.image y) * Real.log (Fintype.card M) :=
  priceVal_shared H.toPrice M y

/-- The same number as Alpöge's charge for the shared tensor in every flat model, `w844658 y * log |M|`
(`w357961.v174784.w930260.w383758`), through `width_eq_w844658`. -/
theorem toFlat_val_shared_eq_w844658 (H : ColdPrice ℚ) {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (y : V → EuclideanSpace ℝ (Fin 2)) :
    (toFlat H).val (w357961.w156992 (w357961.w472680 (A := M) (univ : Finset V)) y) =
      w357961.Flat.w844658 y * Real.log (Fintype.card M) := by
  classical
  rw [toFlat_val_shared, width_eq_w844658]

/-- A cold price over any field of characteristic zero, restricted to `ℚ` (OpenAI's `ColdPrice.restrict`), as an
Alpöge flat price. -/
def toFlatOf {A : Type} [Field A] [CharZero A] (H : ColdPrice A) : w357961.Flat :=
  toFlat (H.restrict (Rat.castHom A))

theorem toFlatOf_val {A : Type} [Field A] [CharZero A] (H : ColdPrice A)
    (x : w357961.w048932 (EuclideanSpace ℝ (Fin 2))) :
    (toFlatOf H).val x = H.real (legLayout x) (Rat.castHom A ∘ x.T) := rfl

theorem toFlatOf_homogeneous {A : Type} [Field A] [CharZero A] (H : ColdPrice A) : (toFlatOf H).w735106 :=
  toFlat_homogeneous _

/-- **A homogeneous Alpöge flat price exists**, from OpenAI's existence theorem `ColdPrice.exists_pf`: the cold price it
gives over `ℚ`, read through the map. -/
theorem exists_flat_homogeneous_of_openai : ∃ F : w357961.Flat, F.w735106 := by
  obtain ⟨H, -⟩ := ColdPrice.exists_pf ℚ
  exact ⟨toFlat H, toFlat_homogeneous H⟩

/-- The same with the product formula kept: OpenAI's cold price over `ℚ` with its product formula, whose Alpöge flat
price is homogeneous. -/
theorem exists_coldPrice_productFormula_toFlat_homogeneous :
    ∃ H : ColdPrice ℚ, H.ProductFormula ∧ (toFlat H).w735106 := by
  obtain ⟨H, hH⟩ := ColdPrice.exists_pf ℚ
  exact ⟨H, hH, toFlat_homogeneous H⟩

/-- From a cold price over any algebraic field of characteristic zero (OpenAI's `exists_pf` over `A`), restricted to
`ℚ`: a homogeneous Alpöge flat price. -/
theorem exists_flat_homogeneous_of_openai_over (A : Type) [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] :
    ∃ F : w357961.Flat, F.w735106 := by
  obtain ⟨H, -⟩ := ColdPrice.exists_pf A
  exact ⟨toFlatOf H, toFlatOf_homogeneous H⟩

end RH.PictureJoins
