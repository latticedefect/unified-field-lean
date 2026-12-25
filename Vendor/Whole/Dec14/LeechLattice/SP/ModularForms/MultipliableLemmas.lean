-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ModularForms/MultipliableLemmas.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Nov02.SpherePackingMathinc.SpherePacking.ModularForms.SummableLemmas.Basic  -- PORT: was `public import SpherePacking.ModularForms.SummableLemmas.Basic`
import Vendor.Whole.Nov02.SpherePackingMathinc.SpherePacking.ModularForms.SummableLemmas.Cotangent  -- PORT: was `public import SpherePacking.ModularForms.SummableLemmas.Cotangent`
import Vendor.Whole.Nov02.SpherePackingMathinc.SpherePacking.ModularForms.SummableLemmas.G2  -- PORT: was `public import SpherePacking.ModularForms.SummableLemmas.G2`
import Vendor.Whole.Nov02.SpherePackingMathinc.SpherePacking.ModularForms.SummableLemmas.QExpansion  -- PORT: was `public import SpherePacking.ModularForms.SummableLemmas.QExpansion`
import Vendor.Whole.Nov02.SpherePackingMathinc.SpherePacking.ModularForms.SummableLemmas.IntPNat  -- PORT: was `public import SpherePacking.ModularForms.SummableLemmas.IntPNat`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Multipliability lemmas for product expansions

This file records basic `Multipliable` and `tprod` lemmas used in modular form product
expansions (notably eta and delta product formulas).

## Main statements
* `MultipliableEtaProductExpansion`
* `MultipliableDeltaProductExpansion_pnat`
* `tprod_ne_zero`
* `tprod_pow`
-/

open scoped BigOperators Real
open UpperHalfPlane Complex _root_.UpperHalfPlane _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

open _root_.Complex in  -- PORT: the body sees Mathlib's namespace, as it did outside `SPPort`
lemma Complex.summable_nat_multipliable_one_add (f : ℕ → ℂ) (hf : Summable f) :
    Multipliable (fun n : ℕ => 1 + f n) :=
  Complex.multipliable_of_summable_log (Complex.summable_log_one_add_of_summable hf)

/-- A basic nonvanishing lemma for the factors in the eta product on `ℍ`. -/
theorem term_ne_zero (z : ℍ) (n : ℕ) :  -- PORT: dropped `public`
    1 - cexp (2 * ↑π * Complex.I * (↑n + 1) * ↑z) ≠ 0 := by
  refine sub_ne_zero.2 (by intro h; simpa [h.symm] using exp_upperHalfPlane_lt_one_nat z n)

theorem ball_pow_ne_1 (x : ℂ) (hx : x ∈ Metric.ball 0 1) (n : ℕ) :
    1 + (fun n ↦ -x ^ (n + 1)) n ≠ 0 := by
  have hx' : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hxn : ‖x ^ (n + 1)‖ < 1 := by
    simpa [norm_pow] using pow_lt_one₀ (norm_nonneg x) hx' (Nat.succ_ne_zero n)
  simpa [sub_eq_add_neg] using
    (sub_ne_zero.mpr (by intro h; exact (ne_of_lt hxn) (by simp [h.symm])))

/-- If `x` lies in the open unit ball, then `∏ (1 - x^(i+1))` is a convergent infinite product. -/
theorem multipliable_lt_one (x : ℂ) (hx : x ∈ Metric.ball 0 1) :  -- PORT: dropped `public`
  Multipliable fun i ↦ 1 - x ^ (i+ 1) := by
  have := Complex.summable_nat_multipliable_one_add (fun n : ℕ => -x ^ (n + 1)) ?_
  · simpa [sub_eq_add_neg] using this
  simpa [summable_neg_iff, summable_nat_add_iff, summable_geometric_iff_norm_lt_one,
    Metric.mem_ball, dist_zero_right] using hx

/-- The eta product factors `∏ (1 - exp(2π i (n+1) z))` form a convergent infinite product. -/
lemma MultipliableEtaProductExpansion (z : ℍ) :  -- PORT: dropped `public`
    Multipliable (fun (n : ℕ) => (1 - cexp (2 * π * Complex.I * (n + 1) * z)) ) := by
  refine (Complex.summable_nat_multipliable_one_add
    (fun n : ℕ ↦ -cexp (2 * π * Complex.I * (n + 1) * z)) ?_).congr ?_
  · rw [← summable_norm_iff]
    simpa using summable_exp_pow z
  intro n
  simp [sub_eq_add_neg]

/-- A `ℕ+`-indexed variant of `MultipliableEtaProductExpansion`. -/
lemma MultipliableEtaProductExpansion_pnat (z : ℍ) :  -- PORT: dropped `public`
  Multipliable (fun (n : ℕ+) => (1 - cexp (2 * π * Complex.I * n * z))) := by
  refine (multipliable_pnat_iff_multipliable_succ
    (f := fun n : ℕ ↦ (1 - cexp (2 * π * Complex.I * n * z)))).2 ?_
  simpa using MultipliableEtaProductExpansion z

/-- If each factor is nonzero and the logarithms are summable, then the `tprod` is nonzero. -/
lemma tprod_ne_zero (x : ℍ) (f : ℕ → ℍ → ℂ) (hf : ∀ i x, 1 + f i x ≠ 0)  -- PORT: dropped `public`
  (hu : ∀ x : ℍ, Summable fun n => f n x) : (∏' i : ℕ, (1 + f i) x) ≠ 0 := by
  have htprod :=
    Complex.cexp_tsum_eq_tprod (fun n => hf n x) (Complex.summable_log_one_add_of_summable (hu x))
  simpa [htprod, Pi.add_apply, Pi.one_apply] using
    Complex.exp_ne_zero (∑' n : ℕ, log (1 + f n x))

/-- If `f` is multipliable, then so is `fun i => f i ^ n`. -/
lemma Multipliable_pow {ι : Type*} (f : ι → ℂ) (hf : Multipliable f) (n : ℕ) :  -- PORT: dropped `public`
    Multipliable (fun i => f i ^ n) := by
  simpa using! hf.map (g := powMonoidHom n) (hg := by simpa using! continuous_pow n)

/-- The delta product factors `∏ (1 - exp(2π i n z))^24` form a convergent infinite product. -/
lemma MultipliableDeltaProductExpansion_pnat (z : ℍ) :  -- PORT: dropped `public`
  Multipliable (fun (n : ℕ+) => (1 - cexp (2 * π * Complex.I * n * z))^24) := by
  apply Multipliable_pow
  apply MultipliableEtaProductExpansion_pnat z

/-- For a multipliable family, the `tprod` commutes with taking a fixed power. -/
lemma tprod_pow (f : ℕ → ℂ) (hf : Multipliable f) (n : ℕ) :  -- PORT: dropped `public`
    (∏' (i : ℕ), f i) ^ n = ∏' (i : ℕ), (f i) ^ n := by
  simpa using hf.map_tprod (g := powMonoidHom n) (hg := by simpa using! continuous_pow n)

variable {a a₁ a₂ : ℝ} {ι : Type*}

theorem hasProd_le_nonneg (f g : ι → ℝ) (h : ∀ i, f i ≤ g i) (h0 : ∀ i, 0 ≤ f i)
  (hf : HasProd f a₁) (hg : HasProd g a₂) : a₁ ≤ a₂ :=
  le_of_tendsto_of_tendsto' hf hg fun _ ↦ Finset.prod_le_prod (fun i _ ↦ h0 i) (fun i _ ↦ h i)

open _root_.HasProd in  -- PORT: the body sees Mathlib's namespace, as it did outside `SPPort`
theorem HasProd.le_one_nonneg (g : ℕ → ℝ) (h : ∀ i, g i ≤ 1) (h0 : ∀ i, 0 ≤ g i)
    (ha : HasProd g a) : a ≤ 1 :=
  hasProd_le_nonneg (f := g) (g := fun _ => 1) h h0 ha hasProd_one

theorem one_le_tprod_nonneg (g : ℕ → ℝ) (h : ∀ i, g i ≤ 1) (h0 : ∀ i, 0 ≤ g i) :
    ∏' i, g i ≤ 1 := by
  by_cases hg : Multipliable g
  · apply HasProd.le_one_nonneg g h h0 hg.hasProd  -- PORT: was `hg.hasProd.le_one_nonneg g h h0` (dot notation on a lemma of this file)
  · rw [tprod_eq_one_of_not_multipliable hg]

end SPPort  -- PORT: see the namespace line

namespace Complex  -- PORT: aliases for dot notation on the port's extensions of `Complex`
export SPPort.Complex (summable_nat_multipliable_one_add)
end Complex

namespace HasProd  -- PORT: aliases for dot notation on the port's extensions of `HasProd`
export SPPort.HasProd (le_one_nonneg)
end HasProd
