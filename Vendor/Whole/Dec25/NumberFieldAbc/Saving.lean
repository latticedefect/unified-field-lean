import Vendor.Whole.Dec25.NumberFieldAbc.Data
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# The saving from divisors, over a number field

OpenAI's `Saving.place` (`Rational/Transfer.lean`) turns three pairwise coprime natural divisors of three integer
probes, and a size bound on the first probe, into the gauge saving `LooseProbeData.Saves` at the places of any number
field. Over `ℚ` the divisors are rational integers and there is one archimedean place.

`saves_of_divisors` is the number-field form: divisors `δ l ∈ 𝓞 F` of the three blocks, pairwise coprime, and at each
archimedean place `w` a bound `exp (a w)` on one block of our choice (`choice w`; the block whose entry is small at `w`).
The saving is then

`∑_w (mult w / [F : ℚ]) · (a w − ∑_l log |δ l|_w) ≤ − saving`,

archimedean data only: at the finite places the divisors pay exactly what the product formula takes back at infinity.
-/

set_option autoImplicit false

noncomputable section

open Real NumberField Module
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge

namespace RH.NumberFieldAbc

variable {F : Type} [Field F] [NumberField F]

/-- The archimedean correction: `g (inf w) = c w`, zero at the finite places. -/
def archOnly (c : InfinitePlace F → ℝ) : Place F → ℝ
  | .inf w => c w
  | .fin _ => 0

theorem hasMean_archOnly (c : InfinitePlace F → ℝ) :
    HasMean (archOnly c) (∑ w, ((w.mult : ℝ) / finrank ℚ F) * c w) := by
  classical
  have hsupp : Function.support (fun v : Place F => v.weight * archOnly c v) ⊆
      (Finset.univ.image Place.inf : Finset (Place F)) := by
    intro v hv
    cases v with
    | inf w => simp
    | fin z => simp [archOnly] at hv
  have hfin : (Function.support (archOnly c)).Finite := by
    refine (Finset.univ.image (Place.inf (K := F))).finite_toSet.subset ?_
    intro v hv
    cases v with
    | inf w => simp
    | fin z => simp [archOnly] at hv
  refine ⟨hfin, ?_⟩
  rw [mean_place, finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_image (fun x _ y _ h => Place.inf.inj h)]
  rfl

/-- **Saving from divisors.** Pairwise coprime divisors of the three blocks and archimedean bounds on chosen blocks
give OpenAI's gauge saving, with mean the archimedean balance. -/
theorem saves_of_divisors {Row Col : Type} (M : Fin 3 → Matrix Row Col (𝓞 F))
    (δ : Fin 3 → 𝓞 F) (hδ : ∀ l, δ l ≠ 0) (hcop : Pairwise fun i j => IsCoprime (δ i) (δ j))
    (hdiv : ∀ l r c, δ l ∣ M l r c)
    (a : InfinitePlace F → ℝ) (choice : InfinitePlace F → Fin 3)
    (harch : ∀ w r c, w ((M (choice w) r c : 𝓞 F) : F) ≤ exp (a w)) {saving : ℝ}
    (hmean : ∑ w, ((w.mult : ℝ) / finrank ℚ F) *
      (a w - ∑ l, log (w ((δ l : 𝓞 F) : F))) ≤ -saving) :
    ∃ f : Place F → ℝ, Light f ∧ mean f ≤ -saving ∧
      ∀ v : Place F, ∃ l : Fin 3, ∀ r c, v.abv ((M l r c : 𝓞 F) : F) ≤ exp (f v) := by
  classical
  let c : InfinitePlace F → ℝ := fun w => a w - ∑ l, log (w ((δ l : 𝓞 F) : F))
  let f : Place F → ℝ := fun v => (∑ l, log (v.abv ((δ l : 𝓞 F) : F))) + archOnly c v
  have hsum : HasMean (fun v : Place F => ∑ l, log (v.abv ((δ l : 𝓞 F) : F))) 0 := by
    simpa only [Finset.sum_const_zero] using
      hasMean_sum (s := Finset.univ) (f := fun l (v : Place F) => log (v.abv ((δ l : 𝓞 F) : F)))
        (m := fun _ => 0) (fun l _ => by simpa using hasMean_log (P := Place F) ((δ l : 𝓞 F) : F))
  have hf : HasMean f (0 + ∑ w, ((w.mult : ℝ) / finrank ℚ F) * c w) :=
    hsum.add (hasMean_archOnly c)
  refine ⟨f, hf.light, ?_, ?_⟩
  · rw [hf.eq, zero_add]
    exact hmean
  intro v
  cases v with
  | inf w =>
    refine ⟨choice w, fun r c' => ?_⟩
    have : f (Place.inf w) = a w := by
      simp only [f, archOnly, c, Place.abv_inf]
      change (∑ l, log (w ((δ l : 𝓞 F) : F))) + (a w - ∑ l, log (w ((δ l : 𝓞 F) : F))) = a w
      ring
    rw [this]
    exact harch w r c'
  | fin z =>
    -- At most one divisor is a non-unit at `z`.
    obtain ⟨l, hl⟩ : ∃ l, ∀ j ≠ l, δ j ∉ z.asIdeal := by
      by_cases h : ∃ l, δ l ∈ z.asIdeal
      · obtain ⟨l, hl⟩ := h
        refine ⟨l, fun j hjl hj => ?_⟩
        obtain ⟨u, v, huv⟩ := hcop hjl
        apply z.isPrime.ne_top
        rw [Ideal.eq_top_iff_one, ← huv]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hj) (Ideal.mul_mem_left _ _ hl)
      · push Not at h
        exact ⟨0, fun j _ => h j⟩
    refine ⟨l, fun r c' => ?_⟩
    have hfz : f (Place.fin z) = log (z.abv ((δ l : 𝓞 F) : F)) := by
      simp only [f, archOnly, add_zero, Place.abv_fin]
      rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
      intro j _ hjl
      rw [(z.abv_eq_one_iff _).mpr (hl j hjl), log_one]
    rw [hfz]
    have hpos : 0 < z.abv ((δ l : 𝓞 F) : F) :=
      (z.abv).pos (RingOfIntegers.coe_ne_zero_iff.mpr (hδ l))
    rw [exp_log hpos]
    obtain ⟨q, hq⟩ := hdiv l r c'
    rw [Place.abv_fin, hq]
    push_cast
    rw [map_mul]
    exact mul_le_of_le_one_right (z.abv.nonneg _) (z.abv_le_one q)

end RH.NumberFieldAbc
