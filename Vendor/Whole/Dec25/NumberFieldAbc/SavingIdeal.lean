import Vendor.Whole.Dec25.NumberFieldAbc.Divisors
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# The saving from divisor ideals

Step 5 of the number-field form of OpenAI's `build` (`NOTES.md`). Over `ℚ`, and in `saves_of_divisors`
(`Saving.lean`), the three probe blocks have pairwise coprime element divisors. Over `F` the representatives of
non-principal factors carry cofactors, and the divisors are ideals `𝔍 l`.

* `exists_pow_eq_span`: `𝔍 ^ h = (δ)` with `h` the class number (finiteness of the class group).
* `saves_of_idealDivisors`: pairwise coprime ideals `𝔍 l` containing the entries of block `l`, and an archimedean
  bound `exp(a w)` on a chosen block at each infinite place, give OpenAI's gauge saving as soon as
  `∑_w (mult w / [F:ℚ]) a w − (1/[F:ℚ]) ∑_l log N 𝔍 l ≤ − saving`. The gauge at a finite place `v` is
  `(1/h) log |δ l|_v`: an entry `m ∈ 𝔍 l` has `m^h ∈ (δ l)`, so `|m|_v ≤ |δ l|_v^{1/h}`, and the product formula for
  `δ l` turns the finite places into `(1/h) log |N δ l| = log N 𝔍 l` at infinity.
* `NFDataI`: `NFDataD` with divisor ideals; `NFDataI.toNFData`.
-/

set_option autoImplicit false

noncomputable section

open Real NumberField Module Ideal
open OAI.NumberTheory.ABC.Effective
open OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open scoped nonZeroDivisors

namespace RH.NumberFieldAbc

variable {F : Type} [Field F] [NumberField F]

/-- **`𝔍 ^ h` is principal**, `h` the class number. -/
theorem exists_pow_eq_span (J : Ideal (𝓞 F)) (hJ : J ≠ 0) :
    ∃ δ : 𝓞 F, J ^ classNumber F = span {δ} := by
  have hmem := mem_nonZeroDivisors_of_ne_zero hJ
  have h1 : ClassGroup.mk0 ⟨J ^ classNumber F, pow_mem hmem _⟩ = 1 := by
    have e : (⟨J ^ classNumber F, pow_mem hmem _⟩ : (Ideal (𝓞 F))⁰) =
        (⟨J, hmem⟩ : (Ideal (𝓞 F))⁰) ^ classNumber F := by
      ext1; simp
    rw [e, map_pow, classNumber]
    exact pow_card_eq_one
  obtain ⟨δ, hδ⟩ := ((ClassGroup.mk0_eq_one_iff (pow_mem hmem _)).mp h1).principal
  exact ⟨δ, by rw [hδ]⟩

theorem sum_mult_log (y : F) (hy : y ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w y) = Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, Real.log_prod (fun w _ => pow_ne_zero _ (by
    rw [Ne, map_eq_zero]; exact hy))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

/-- **Saving from divisor ideals.** -/
theorem saves_of_idealDivisors {Row Col : Type} (M : Fin 3 → Matrix Row Col (𝓞 F))
    (J : Fin 3 → Ideal (𝓞 F)) (hJ : ∀ l, J l ≠ 0) (hcop : Pairwise fun i j => IsCoprime (J i) (J j))
    (hmem : ∀ l r c, M l r c ∈ J l)
    (a : InfinitePlace F → ℝ) (choice : InfinitePlace F → Fin 3)
    (harch : ∀ w r c, w ((M (choice w) r c : 𝓞 F) : F) ≤ exp (a w)) {saving : ℝ}
    (hmean : ∑ w, ((w.mult : ℝ) / finrank ℚ F) * a w -
      (∑ l, Real.log (absNorm (J l) : ℝ)) / finrank ℚ F ≤ -saving) :
    ∃ f : Place F → ℝ, Light f ∧ mean f ≤ -saving ∧
      ∀ v : Place F, ∃ l : Fin 3, ∀ r c, v.abv ((M l r c : 𝓞 F) : F) ≤ exp (f v) := by
  classical
  set h := classNumber F with hh
  have hpos : 0 < h := classNumber_pos F
  have hR : (0 : ℝ) < h := by exact_mod_cast hpos
  have hδ := fun l => exists_pow_eq_span (J l) (hJ l)
  choose δ hδ using hδ
  have hδ0 : ∀ l, δ l ≠ 0 := by
    intro l h0
    have := hδ l
    rw [h0, span_singleton_eq_bot.mpr rfl] at this
    exact hJ l (pow_eq_zero_iff hpos.ne' |>.mp (by rw [this]; rfl))
  have hδF : ∀ l, ((δ l : 𝓞 F) : F) ≠ 0 := fun l => RingOfIntegers.coe_ne_zero_iff.mpr (hδ0 l)
  let c : InfinitePlace F → ℝ := fun w => a w - ∑ l, (1 / h) * Real.log (w ((δ l : 𝓞 F) : F))
  let f : Place F → ℝ := fun v => (∑ l, (1 / h) * Real.log (v.abv ((δ l : 𝓞 F) : F))) + archOnly c v
  have hsum : HasMean (fun v : Place F => ∑ l, (1 / h) * Real.log (v.abv ((δ l : 𝓞 F) : F))) 0 := by
    simpa only [Finset.sum_const_zero, mul_zero] using
      hasMean_sum (s := Finset.univ)
        (f := fun l (v : Place F) => (1 / h) * Real.log (v.abv ((δ l : 𝓞 F) : F)))
        (m := fun _ => (1 / h) * 0) (fun l _ =>
          (hasMean_log (P := Place F) ((δ l : 𝓞 F) : F)).const_mul (1 / h))
  have hf : HasMean f (0 + ∑ w, ((w.mult : ℝ) / finrank ℚ F) * c w) :=
    hsum.add (hasMean_archOnly c)
  -- the archimedean correction is the ideal norms
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hc : ∑ w, ((w.mult : ℝ) / finrank ℚ F) * c w = ∑ w, ((w.mult : ℝ) / finrank ℚ F) * a w -
      (∑ l, Real.log (absNorm (J l) : ℝ)) / finrank ℚ F := by
    have hl : ∀ l, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((δ l : 𝓞 F) : F)) =
        h * Real.log (absNorm (J l) : ℝ) := by
      intro l
      rw [sum_mult_log _ (hδF l)]
      have hN : (absNorm (span {δ l}) : ℝ) = |((Algebra.norm ℚ ((δ l : 𝓞 F) : F) : ℚ) : ℝ)| := by
        rw [absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, ← Algebra.coe_norm_int]
        push_cast; rfl
      rw [← hN, ← hδ l, map_pow, Nat.cast_pow, Real.log_pow]
    simp only [c, mul_sub, Finset.sum_sub_distrib]
    congr 1
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) / finrank ℚ F *
          ∑ l, 1 / (h : ℝ) * Real.log (w ((δ l : 𝓞 F) : F)) =
        (1 / (h * finrank ℚ F)) * ∑ l, ∑ w : InfinitePlace F,
          (w.mult : ℝ) * Real.log (w ((δ l : 𝓞 F) : F)) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          field_simp
      _ = (∑ l, Real.log (absNorm (J l) : ℝ)) / finrank ℚ F := by
          simp_rw [hl]
          rw [← Finset.mul_sum]
          field_simp
  refine ⟨f, hf.light, ?_, ?_⟩
  · rw [hf.eq, zero_add, hc]
    exact hmean
  intro v
  cases v with
  | inf w =>
    refine ⟨choice w, fun r c' => ?_⟩
    have : f (Place.inf w) = a w := by
      simp only [f, archOnly, c, Place.abv_inf]
      change (∑ l, 1 / (h : ℝ) * Real.log (w ((δ l : 𝓞 F) : F))) +
        (a w - ∑ l, 1 / (h : ℝ) * Real.log (w ((δ l : 𝓞 F) : F))) = a w
      ring
    rw [this]
    exact harch w r c'
  | fin z =>
    obtain ⟨l, hl⟩ : ∃ l, ∀ j ≠ l, δ j ∉ z.asIdeal := by
      by_cases hz : ∃ l, δ l ∈ z.asIdeal
      · obtain ⟨l, hl⟩ := hz
        refine ⟨l, fun j hjl hj => ?_⟩
        have hle : ∀ i, δ i ∈ z.asIdeal → J i ≤ z.asIdeal := by
          intro i hi
          have : J i ^ h ≤ z.asIdeal := by
            rw [hδ i, span_le, Set.singleton_subset_iff]; exact hi
          exact z.isPrime.le_of_pow_le this
        have hcp : IsCoprime (J j) (J l) := hcop hjl
        rw [Ideal.isCoprime_iff_sup_eq] at hcp
        have : J j ⊔ J l ≤ z.asIdeal := sup_le (hle j hj) (hle l hl)
        rw [hcp, top_le_iff] at this
        exact z.isPrime.ne_top this
      · push Not at hz
        exact ⟨0, fun j _ => hz j⟩
    refine ⟨l, fun r c' => ?_⟩
    have hfz : f (Place.fin z) = (1 / h) * Real.log (z.abv ((δ l : 𝓞 F) : F)) := by
      simp only [f, archOnly, add_zero, Place.abv_fin]
      rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
      intro j _ hjl
      rw [(z.abv_eq_one_iff _).mpr (hl j hjl), Real.log_one, mul_zero]
    rw [hfz, Place.abv_fin]
    have hpos' : 0 < z.abv ((δ l : 𝓞 F) : F) := (z.abv).pos (hδF l)
    -- `m ^ h ∈ (δ l)`
    have hmh : (M l r c') ^ h ∈ span {δ l} := by
      rw [← hδ l]; exact Ideal.pow_mem_pow (hmem l r c') h
    obtain ⟨q, hq⟩ := mem_span_singleton'.mp hmh
    have hle : z.abv (((M l r c') : 𝓞 F) : F) ^ h ≤ z.abv ((δ l : 𝓞 F) : F) := by
      rw [← map_pow, ← map_pow, ← hq, map_mul, map_mul]
      exact mul_le_of_le_one_left (z.abv.nonneg _) (z.abv_le_one q)
    by_cases h0 : z.abv (((M l r c') : 𝓞 F) : F) = 0
    · rw [h0]; exact (exp_pos _).le
    have hm0 : 0 < z.abv (((M l r c') : 𝓞 F) : F) := lt_of_le_of_ne (z.abv.nonneg _) (Ne.symm h0)
    rw [← Real.exp_log hm0, exp_le_exp]
    have := Real.log_le_log (pow_pos hm0 h) hle
    rw [Real.log_pow] at this
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hR]
    linarith

/-! ## One-target data with divisor ideals -/

/-- `NFDataD` with divisor ideals in place of divisor elements. -/
structure NFDataI (P : Params) (ε : ℝ) (F : Type) [Field F] [NumberField F] where
  σ : Type
  [σFin : Fintype σ]
  [σDec : DecidableEq σ]
  [σNe : Nonempty σ]
  E : ℕ
  G : FormR (𝓞 F) σ E
  rs : G.Row ε P.T (Jof P) → 𝓞 F
  rs_ne : ∀ r, rs r ≠ 0
  z : P.Label → σ → ℤ
  label : ∀ i, G.IsLabel (z i)
  axis_bound : Fintype.card σ ≤ P.Q
  z_none (x : σ) : |(z none x : ℝ)| ≤ exp (2 * P.H / P.k)
  z_some (ℓ : P.primes) (x : σ) : |(z (some ℓ) x : ℝ)| ≤ exp (P.X ^ 5)
  z_congr (ℓ : P.primes) (x : σ) : (ℓ.val : ℤ) ^ P.s ∣ z none x - z (some ℓ) x
  row : log (Fintype.card (G.Row ε P.T (Jof P))) ≤ P.X ^ 5
  col : log (Fintype.card (Mon σ (Jof P))) ≤ P.X ^ 5
  aspect : log (Fintype.card (G.Row ε P.T (Jof P))) ≤
    P.σ.n + log (Fintype.card (Mon σ (Jof P)))
  upper_inf : ∀ (i : P.Label) (l : Fin 3) (w : InfinitePlace F) (r : G.Row ε P.T (Jof P))
    (c : Mon σ (Jof P)),
    w (((Matrix.diagonal rs * G.S ε P.T (Jof P) (z i) l) r c : 𝓞 F) : F) ≤ exp (3 * P.height i)
  /-- Divisor ideals of the three target blocks. -/
  J : Fin 3 → Ideal (𝓞 F)
  J_ne : ∀ l, J l ≠ 0
  J_coprime : Pairwise fun i j => IsCoprime (J i) (J j)
  J_mem : ∀ l r c, (Matrix.diagonal rs * G.S ε P.T (Jof P) (z none) l) r c ∈ J l
  a : InfinitePlace F → ℝ
  choice : InfinitePlace F → Fin 3
  arch : ∀ w r c,
    w (((Matrix.diagonal rs * G.S ε P.T (Jof P) (z none) (choice w)) r c : 𝓞 F) : F) ≤ exp (a w)
  balance : ∑ w, ((w.mult : ℝ) / finrank ℚ F) * a w -
    (∑ l, Real.log (absNorm (J l) : ℝ)) / finrank ℚ F ≤ -P.σ.zeta * P.height none

attribute [instance] NFDataI.σFin NFDataI.σDec NFDataI.σNe

/-- Data with divisor ideals give `NFData`. -/
def NFDataI.toNFData {P : Params} {ε : ℝ} {F : Type} [Field F] [NumberField F] (D : NFDataI P ε F) :
    NFData P ε F where
  σ := D.σ
  E := D.E
  G := D.G
  rs := D.rs
  rs_ne := D.rs_ne
  z := D.z
  label := D.label
  axis_bound := D.axis_bound
  z_none := D.z_none
  z_some := D.z_some
  z_congr := D.z_congr
  row := D.row
  col := D.col
  aspect := D.aspect
  upper i l v r c :=
    upper_of_inf (fun w => D.upper_inf i l w r c) v
  saving := by
    obtain ⟨f, hf, hm, hv⟩ :=
      saves_of_idealDivisors (fun l => Matrix.diagonal D.rs * D.G.S ε P.T (Jof P) (D.z none) l) D.J
        D.J_ne D.J_coprime D.J_mem D.a D.choice D.arch (saving := P.σ.zeta * P.height none)
        (by rw [← neg_mul]; exact D.balance)
    exact ⟨f, hf, by rw [neg_mul]; exact hm, hv⟩

end RH.NumberFieldAbc

#print axioms RH.NumberFieldAbc.saves_of_idealDivisors
#print axioms RH.NumberFieldAbc.NFDataI.toNFData
