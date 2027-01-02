import Vendor.Whole.Jan01.ZerosBalance.Fields
import Vendor.Whole.Jan01.ClosedSums.Closed
import Vendor.Whole.Jan01.ClosedSums.Colour
import Vendor.Whole.Jan01.ClosedSums.Momentum

/-!
# The balance of the places is Gauss's law on the network of the legs

Tom, 2027-01-01: "Join the physics".

`RH.ClosedSums.current_iff` is Gauss's law on any finite network, with charges in any abelian group: a source is the outflow of a current
exactly when it sums to zero over each joined piece. The tree reads it as the law of electric charge, of colour modulo `N`
(`su_colour`) and of the momentum of a Gowdy universe round its circle (`momentum_closes`). Here the arithmetic balances are put on it.

**The network of the places.** A set of legs `ι`, and one more place, `∞`. One arrow from each leg to `∞` (`star`): the star that the
shtuka's legs make with infinity. It is joined (`star_joined`), so Gauss's law there says that the source sums to zero (`star_law`), and
on a star the current is forced: on the arrow of a leg it is the source at that leg (`star_current`).

* **`shtuka_gauss`**: a lattice modification balanced with `∞` as a leg (`BalancedInf`) is exactly a source on the star of its legs that
  is the outflow of a current. The source at the leg `p` is the local change of degree `v_p[L' : M] log p − v_p[L : M] log p`; at `∞` it is
  `−(n/2) log c`, the scaling of the form. The current carries each leg's change to `∞` (`shtuka_current`).
* **`zeros_gauss`**: over every number field `K`, multiply a tensor by `a ∈ Kˣ`. The weighted prices lost at the finite places that `a`
  touches, with minus the degree lost by the line at `∞`, over `[K : ℚ]`, are a source on the star of those places that is the outflow of
  a current, and the current on the arrow of `v` is the price lost at `v`. This is `field_balance` read on the network.
* **`divisor_gauss`**: the same for the divisor of `a` itself, `weight_v · log |a|_v` at each place: the product formula of `K` is Gauss's
  law on the star of the places of `a`.
* **`one_law`**: Gauss's law on any network, with the shtuka's balance, the zeros' balance over every number field, the product formula,
  the colour of a closed slice and the momentum of a Gowdy universe among its cases.

**Triviality check.** On a joined network Gauss's law is exactly that the source sums to zero, so each arithmetic case is its sum
condition: for the shtuka `degChangeInf = 0`, for the zeros `field_balance`, for the divisor the product formula. The law gives nothing
that those sums do not. What the network adds is the current, forced on the star, which carries the change at each leg to `∞`. The colour
and momentum cases are on other networks (a slice of the 4D lattice, a ring), with other charges (`ℤ/N`, the momentum).

**Not here.** A network whose arrows come from the arithmetic (the Hecke network of the supersingular curves, which `family_source` uses,
or the loops of the primes) carrying the shtuka's degree as its source. A physical reading of `∞` as a place of the lattice.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ZerosBalance.Gauss

open RH.ClosedSums OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence
  NumberField Finset
open OAI.NumberTheory.Transcendence.Tensor
open RH.ZerosBalance.Fields (lineDeg field_balance)

/-! ## 1. The star of the legs -/

section Star

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [AddCommGroup A]

/-- The arrow of the leg `p` starts at `p`. -/
def src : ι → Option ι := some

/-- Every arrow ends at `∞`. -/
def tgt : ι → Option ι := fun _ => none

theorem star_joined (x y : Option ι) : Joined src tgt Set.univ x y := by
  have h : ∀ x : Option ι, Joined src tgt Set.univ x none := fun x => by
    cases x with
    | none => exact .refl _
    | some p => exact .rel _ _ ⟨p, trivial, rfl, rfl⟩
  exact (h x).trans _ _ _ (h y).symm

/-- On the star, what the current carries out of the leg `p` is the current on its arrow. -/
theorem star_div (j : ι → A) (p : ι) : div src tgt j (some p) = j p := by
  classical
  simp only [div, src, tgt, Option.some_inj, reduceCtorEq, if_false, sub_zero]
  rw [Finset.sum_ite_eq' Finset.univ p j, if_pos (Finset.mem_univ p)]

/-- **Gauss's law on the star**: a source is the outflow of a current exactly when it sums to zero. -/
theorem star_law (s : Option ι → A) : (∃ j : ι → A, div src tgt j = s) ↔ ∑ x, s x = 0 := by
  rw [← balanced_iff_sum (on := Set.univ) star_joined s, ← current_iff]
  exact ⟨fun ⟨j, h⟩ => ⟨j, fun e he => absurd trivial he, h⟩, fun ⟨j, _, h⟩ => ⟨j, h⟩⟩

/-- **On the star the current is forced**: on the arrow of a leg it is the source at that leg. -/
theorem star_current {s : Option ι → A} {j : ι → A} (h : div src tgt j = s) (p : ι) : j p = s (some p) := by
  rw [← h, star_div]

end Star

/-! ## 2. The shtuka -/

section Shtuka

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (E : RH.CdBalance.InfModification ι)

/-- The shtuka's source on the star of its legs: the local change of degree at each leg, the scaling `−(n/2) log c` at `∞`. -/
def shtukaSource : Option E.legs → ℝ
  | none => -((Fintype.card ι : ℝ) / 2 * Real.log E.scale)
  | some p => E.localChange p

theorem sum_shtukaSource : ∑ x, shtukaSource E x = RH.CdBalance.degChangeInf E.toLegModification (Fintype.card ι) E.scale := by
  rw [Fintype.sum_option, RH.CdBalance.degChangeInf, E.degChange_eq_sum, shtukaSource]
  simp only [shtukaSource]
  rw [Finset.sum_coe_sort E.legs (fun p => E.localChange p)]
  ring

/-- **The shtuka's balance with `∞` as a leg is Gauss's law on the star of its legs.** -/
theorem shtuka_gauss : E.BalancedInf ↔ ∃ j : E.legs → ℝ, div src tgt j = shtukaSource E := by
  rw [star_law, sum_shtukaSource, E.balancedInf_iff]

/-- **The current carries each leg's change of degree to `∞`.** -/
theorem shtuka_current (h : E.BalancedInf) :
    ∃ j : E.legs → ℝ, div src tgt j = shtukaSource E ∧ ∀ p, j p = E.localChange p := by
  obtain ⟨j, hj⟩ := (shtuka_gauss E).1 h
  exact ⟨j, hj, fun p => star_current hj p⟩

end Shtuka

/-! ## 3. The zeros, over every number field -/

section Zeros

variable {K : Type} [Field K] [NumberField K]

/-- The prices lost at the finite places of `S`, and minus the degree lost by the line at `∞`, over `[K : ℚ]`. -/
def zerosSource {S' X : Type} [Fintype X] (S : Finset (OAI.NumberTheory.Transcendence.Arith.FinPlace K))
    (P : ∀ v : OAI.NumberTheory.Transcendence.Arith.FinPlace K, FlexPrice S' (FinPlace.abv v)) (L : Layout S' X) (T : X → K) (a : K) :
    Option S → ℝ
  | none => -((lineDeg T - lineDeg (a • T)) / (Module.finrank ℚ K : ℝ))
  | some v => (Place.fin v.1).weight * ((P v).real L T - (P v).real L (a • T))

/-- **The zeros' balance over every number field is Gauss's law on the star of the places of `a`.** For `a ∈ Kˣ` and any finite set `S`
of finite places outside which `|a|_v = 1`, the source is the outflow of a current, and the current on the arrow of `v` is the price lost
at `v`. -/
theorem zeros_gauss {S' X : Type} [Fintype X] (P : ∀ v : OAI.NumberTheory.Transcendence.Arith.FinPlace K, FlexPrice S' (FinPlace.abv v))
    (L : Layout S' X) {T : X → K} (hT : T ≠ 0) {a : K} (ha : a ≠ 0) (S : Finset (OAI.NumberTheory.Transcendence.Arith.FinPlace K))
    (hS : ∀ v ∉ S, FinPlace.abv v a = 1) :
    ∃ j : S → ℝ, div src tgt j = zerosSource S P L T a ∧
      ∀ v, j v = (Place.fin v.1).weight * ((P v).real L T - (P v).real L (a • T)) := by
  obtain ⟨j, hj⟩ := (star_law (zerosSource S P L T a)).2 (by
    have hsupp : Function.support (fun v : OAI.NumberTheory.Transcendence.Arith.FinPlace K =>
        (Place.fin v).weight * ((P v).real L T - (P v).real L (a • T))) ⊆ ↑S := fun v hv => by
      by_contra hvS
      apply hv
      beta_reduce
      rw [RH.ZerosBalance.Fields.drop_smul (P v) L hT ha, hS v hvS, Real.log_one, neg_zero, mul_zero]
    have h := (field_balance P L hT ha).1
    rw [finsum_eq_sum_of_support_subset _ hsupp] at h
    rw [Fintype.sum_option]
    simp only [zerosSource]
    rw [Finset.sum_coe_sort S (fun v => (Place.fin v).weight * ((P v).real L T - (P v).real L (a • T))), h]
    ring)
  exact ⟨j, hj, fun v => star_current hj v⟩

/-- The divisor of `a` on the star of its places: `weight_v log |a|_v` at each finite place of `S`, and the infinite places at `∞`. -/
def divisorSource (S : Finset (OAI.NumberTheory.Transcendence.Arith.FinPlace K)) (a : K) : Option S → ℝ
  | none => ∑ w : InfinitePlace K, (Place.inf w).weight * Real.log ((Place.inf w).abv a)
  | some v => (Place.fin v.1).weight * Real.log ((Place.fin v.1).abv a)

/-- **The product formula of `K` is Gauss's law on the star of the places of `a`.** -/
theorem divisor_gauss {a : K} (ha : a ≠ 0) (S : Finset (OAI.NumberTheory.Transcendence.Arith.FinPlace K))
    (hS : ∀ v ∉ S, FinPlace.abv v a = 1) :
    ∃ j : S → ℝ, div src tgt j = divisorSource S a ∧ ∀ v, j v = (Place.fin v.1).weight * Real.log ((Place.fin v.1).abv a) := by
  obtain ⟨j, hj⟩ := (star_law (divisorSource S a)).2 (by
    have hsupp : Function.HasFiniteSupport (fun v : Place K => v.weight * Real.log (v.abv a)) := by
      refine (Place.hasFiniteMulSupport ha).subset fun v hv e => hv ?_
      change v.weight * Real.log (v.abv a) = 0
      rw [show v.abv a = 1 from e, Real.log_one, mul_zero]
    have hpf := Place.product_formula a
    rw [Place.finsum_split hsupp] at hpf
    have hsub : Function.support (fun v : OAI.NumberTheory.Transcendence.Arith.FinPlace K =>
        (Place.fin v).weight * Real.log ((Place.fin v).abv a)) ⊆ ↑S := fun v hv => by
      by_contra hvS
      apply hv
      change (Place.fin v).weight * Real.log (FinPlace.abv v a) = 0
      rw [hS v hvS, Real.log_one, mul_zero]
    rw [finsum_eq_sum_of_support_subset _ hsub] at hpf
    rw [Fintype.sum_option]
    simp only [divisorSource]
    rw [Finset.sum_coe_sort S (fun v => (Place.fin v).weight * Real.log ((Place.fin v).abv a)), hpf])
  exact ⟨j, hj, fun v => star_current hj v⟩

end Zeros

/-! ## 4. One law -/

/-- **One law.** Gauss's law on any finite network, with charges in any abelian group; among its cases the shtuka's balance with `∞` as a
leg, the zeros' balance over every number field, the product formula of every number field, the colour of a closed slice of the
Yang–Mills lattice and the momentum of a Gowdy universe round its circle. -/
theorem one_law :
    type_of% @current_iff ∧ type_of% @shtuka_gauss ∧ type_of% @zeros_gauss ∧ type_of% @divisor_gauss ∧ type_of% @su_colour ∧
      type_of% @momentum_closes :=
  ⟨@current_iff, @shtuka_gauss, @zeros_gauss, @divisor_gauss, @su_colour, @momentum_closes⟩

end RH.ZerosBalance.Gauss
