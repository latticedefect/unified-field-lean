import Vendor.Whole.Dec31.MeetIntegers.IntegerLegs
import Vendor.Whole.Dec31.MeetIntegers.HNAllRanks
import Vendor.Whole.Dec12.OpenaiErh.OneSitePrice
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global

/-!
# The zeros' product formula over `ℚ` is a bound by an Arakelov degree

Tom, 2027-01-01: "where are we with the balance", "seems like that should be a huge focal point".

`RH.MeetIntegers.IntegerLegs` put three of the four closing steps (Beal's flag, the rank's common quotient, abc's Frey lattice) on one
quantity, the Arakelov degree of a lattice, and left the zeros out: their step is a price on tensors. Here it is joined.

OpenAI's product formula for prices (`ColdPrice.ProductFormulaAt`, proved for one cold price by `ColdPrice.exists_pf`) bounds what a
tensor `T` with integral entries loses at the finite places by `t · arch T`. Over `ℚ`, `arch T` is `log |T|`, `|T|` the euclidean length
of the tensor. The line `ℤT` in `ℝ^X` has covolume `|T|`, so `arch T` is minus its Arakelov degree.

* **`deg_line`**: the line of `T` has Arakelov degree `−arch T`. The degree is Alpöge's `Formalism.F.deg`, which is the tree's `arDeg`
  in full rank (`RH.MeetIntegers.HNAllRanks.allSubHN_full`).
* **`zeros_arakelov`**: there is one cold price such that, for every nonzero tensor over `ℚ` with integral entries, on any number of
  sites, any finite set of primes and any `t > 0`, the total drop at the primes is at most `t` times minus the degree of its line.
* **`drop_smul`**: multiplying a tensor on any layout by an integer `Z ≠ 0` lowers its price at `p` by exactly `v_p(Z) log p`.
* **`scalar_balance`**: so the drops at the primes of `Z` add up exactly to the degree that the line loses, and to the degree that
  `ℤ²` loses to the common quotient mod `|Z|`, the lattice of the rank's step.
* **`four_arakelov`**: the zeros' product formula over `ℚ` and the three closing steps in one statement, each about an Arakelov degree.

**Triviality check.** `deg_line` is `covol (ℤv) = ‖v‖`. The content is OpenAI's `exists_pf`, used by name. `scalar_balance` is their
scalar law with unique factorisation.

**Not here.** Number fields other than `ℚ`, which the proof of the extended Riemann hypothesis needs (there the line is a hermitian
line over the integers of the field). One inequality for the four: the degrees are of different lattices. That the product formulas of
OpenAI and Alpöge are one statement.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ZerosBalance

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
  OAI.NumberTheory.Transcendence.Arith NumberField
open RH.OpenAIERH.Tensor RH.MeetIntegers.ArakelovTime RH.MeetIntegers.IntegerLegs RH.AbsoluteShtuka

/-! ## 1. The line of a tensor -/

section Line

variable {X : Type} [Fintype X]

/-- A tensor with rational entries as a vector of `ℝ^X`. -/
def vec (T : X → ℚ) : EuclideanSpace ℝ X := WithLp.toLp 2 fun x => (T x : ℝ)

/-- The line `ℤT` of a tensor. -/
def line (T : X → ℚ) : Submodule ℤ (EuclideanSpace ℝ X) := Submodule.span ℤ {vec T}

omit [Fintype X] in
theorem vec_ne_zero {T : X → ℚ} (hT : T ≠ 0) : vec T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  intro h
  have := congrArg (fun v : EuclideanSpace ℝ X => v x) h
  exact hx (by simpa [vec] using this)

theorem weight_inf (w : InfinitePlace ℚ) : (Place.inf w).weight = 1 := by
  rw [Place.weight, Place.deg_inf, Subsingleton.elim w Rat.infinitePlace, Module.finrank_self,
    InfinitePlace.mult, if_pos Rat.isReal_infinitePlace]
  norm_num

/-- Over `ℚ` the archimedean term of OpenAI's product formula is the logarithm of the length of the tensor. -/
theorem arch_eq (T : X → ℚ) : Price.arch T = Real.log ‖vec T‖ := by
  rw [Price.arch, Fintype.sum_unique, weight_inf, one_mul, Price.archEu, finsum_eq_sum_of_fintype, EuclideanSpace.norm_eq]
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Subsingleton.elim (default : InfinitePlace ℚ) Rat.infinitePlace, Rat.infinitePlace_apply,
    show ‖vec T x‖ = |((T x : ℚ) : ℝ)| from Real.norm_eq_abs _]
  simp only [Rat.cast_abs]

/-- **The line of a tensor has Arakelov degree `−arch T`.** -/
theorem deg_line {T : X → ℚ} (hT : T ≠ 0) : Formalism.F.deg (line T) = -Price.arch T := by
  rw [Formalism.F.deg, line, (Formalism.F.covolBasic (EuclideanSpace ℝ X)).2 _ (vec_ne_zero hT), arch_eq]

/-- Multiplying the tensor by an integer `Z` lowers the degree of its line by `log |Z|`. -/
theorem deg_line_smul {T : X → ℚ} (hT : T ≠ 0) {Z : ℤ} (hZ : Z ≠ 0) :
    Formalism.F.deg (line ((Z : ℚ) • T)) = Formalism.F.deg (line T) - Real.log |(Z : ℝ)| := by
  have hv : vec ((Z : ℚ) • T) = (Z : ℝ) • vec T := by ext x; simp [vec]
  rw [deg_line hT, deg_line (smul_ne_zero (by exact_mod_cast hZ) hT), arch_eq, arch_eq, hv, norm_smul, Real.norm_eq_abs,
    Real.log_mul (abs_ne_zero.2 (by exact_mod_cast hZ)) (norm_ne_zero_iff.2 (vec_ne_zero hT))]
  ring

end Line

/-! ## 2. The product formula of the zeros -/

/-- **The zeros' product formula as an Arakelov degree.** One cold price serves every nonzero tensor over `ℚ` with integral entries, on
any layout in the plane: over any finite set of primes and at any `t > 0` there are prices at those primes below which the tensor has
lost, in all, at most `t` times minus the Arakelov degree of its line. -/
theorem zeros_arakelov : ∃ H : ColdPrice (AlgebraicClosure ℚ),
    ∀ {X : Type} [Fintype X] (L : Layout Plane X) {T : X → ℚ}, T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
      ∀ (s : Finset (OAI.NumberTheory.Transcendence.Arith.FinPlace ℚ)) {t : ℝ}, 0 < t →
        ∃ P : ∀ v : s, H.Sample (algebraMap ℚ (AlgebraicClosure ℚ)) t v,
          ∑ v : s, v.val.place.weight * (H.real L (algebraMap ℚ (AlgebraicClosure ℚ) ∘ T) -
              (P v).price.real L (algebraMap ℚ (AlgebraicClosure ℚ) ∘ T)) ≤ t * -Formalism.F.deg (line T) := by
  obtain ⟨H, hH⟩ := ColdPrice.exists_pf (AlgebraicClosure ℚ)
  refine ⟨H, fun {X} _ L {T} hT hi s {t} ht => ?_⟩
  obtain ⟨P, hP⟩ := hH (algebraMap ℚ (AlgebraicClosure ℚ)) L hT hi s ht
  refine ⟨P, ?_⟩
  rw [deg_line hT, neg_neg]
  have e : ∑ v : s, v.val.place.weight * (H.real L (algebraMap ℚ (AlgebraicClosure ℚ) ∘ T) -
      (P v).price.real L (algebraMap ℚ (AlgebraicClosure ℚ) ∘ T)) =
      -∑ v : s, v.val.place.weight * ((P v).price.real L (algebraMap ℚ (AlgebraicClosure ℚ) ∘ T) -
        H.real L (algebraMap ℚ (AlgebraicClosure ℚ) ∘ T)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  linarith

/-! ## 3. Whole numbers: the balance is exact -/

/-- **The scalar law on any layout.** Multiplying a tensor `T ≠ 0` by an integer `Z ≠ 0` lowers its price at `p` by `v_p(Z) log p`,
whatever the sites. -/
theorem drop_smul {S X : Type} [Finite X] (p : ℕ) [Fact p.Prime] (P : FlexPrice S (Rat.AbsoluteValue.padic p))
    (L : Layout S X) {T : X → ℚ} (hT : T ≠ 0) {Z : ℤ} (hZ : Z ≠ 0) :
    P.real L T - P.real L ((Z : ℚ) • T) = (padicValInt p Z : ℝ) * Real.log p := by
  have hv : Rat.AbsoluteValue.padic p (Z : ℚ) ≠ 0 := (Rat.AbsoluteValue.padic p).ne_zero_iff.2 (by exact_mod_cast hZ)
  have h1 : P.val L T ≠ ⊥ := by rw [Ne, P.val_eq_bot]; exact hT
  obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.1 h1
  have h2 : P.real L ((Z : ℚ) • T) = Real.log (Rat.AbsoluteValue.padic p (Z : ℚ)) + r := by
    unfold FlexPrice.real
    rw [P.val_smul, ← hr, logBot, if_neg hv]
    rfl
  have h3 : P.real L T = r := by unfold FlexPrice.real; rw [← hr]; rfl
  rw [h2, h3, log_padic_int p hZ]
  ring

/-- **The balance, exactly.** Multiply a tensor `T ≠ 0`, on any layout, by an integer `Z ≠ 0`. What its price loses over the primes of
`Z` is what the Arakelov degree of its line loses, and what `ℤ²` loses to the common quotient mod `|Z|`, the lattice of the rank's
step. -/
theorem scalar_balance {S X : Type} [Fintype X] (P : ∀ p : Nat.Primes, FlexPrice S (@Rat.AbsoluteValue.padic p.1 ⟨p.2⟩))
    (L : Layout S X) {T : X → ℚ} (hT : T ≠ 0) {Z : ℤ} (hZ : Z ≠ 0) :
    ∑ p ∈ Z.natAbs.primeFactors.attach, ((P ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩).real L T -
        (P ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩).real L ((Z : ℚ) • T)) =
      Formalism.F.deg (line T) - Formalism.F.deg (line ((Z : ℚ) • T)) ∧
    Formalism.F.deg (line T) - Formalism.F.deg (line ((Z : ℚ) • T)) =
      arDeg (realLat (⊤ : AddSubgroup (Fin 2 → ℤ))) - arDeg (realLat (RH.BsdRank.quotN Z.natAbs)) := by
  have hN : 0 < Z.natAbs := Int.natAbs_pos.2 hZ
  have hq := quot_arakelov hN
  have hs := RH.BsdRank.quotMod_degChange_eq_sum hN
  rw [RH.BsdRank.quotMod_degChange hN] at hs
  have hlog : Real.log |(Z : ℝ)| = Real.log (Z.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hd : Formalism.F.deg (line T) - Formalism.F.deg (line ((Z : ℚ) • T)) = Real.log (Z.natAbs : ℝ) := by
    rw [deg_line_smul hT hZ, hlog]; ring
  refine ⟨?_, by rw [hd]; linarith⟩
  have h1 : ∀ p ∈ Z.natAbs.primeFactors.attach, ((P ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩).real L T -
      (P ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩).real L ((Z : ℚ) • T)) =
      (Z.natAbs.factorization p.1 : ℝ) * Real.log p.1 := fun p _ => by
    have hp := Nat.prime_of_mem_primeFactors p.2
    have : Fact p.1.Prime := ⟨hp⟩
    rw [drop_smul p.1 _ L hT hZ, Nat.factorization_def _ hp]
    rfl
  rw [Finset.sum_congr rfl h1,
    Finset.sum_attach Z.natAbs.primeFactors fun p => (Z.natAbs.factorization p : ℝ) * Real.log p, hd]
  rw [Finset.sum_neg_distrib] at hs
  linarith

/-! ## 4. The four closing steps -/

/-- **The product formula of the zeros over `ℚ`, and the closing steps of the rank, Beal and abc, are four statements about Arakelov
degree.** -/
theorem four_arakelov :
    type_of% zeros_arakelov ∧ type_of% @quot_arakelov ∧ type_of% @flag_arakelov ∧ type_of% @frey_arakelov :=
  ⟨zeros_arakelov, @quot_arakelov, @flag_arakelov, @frey_arakelov⟩

end RH.ZerosBalance
