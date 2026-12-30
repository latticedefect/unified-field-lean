import Vendor.Whole.Dec29.ThroatLattice.CodeDuality
import Vendor.Whole.Dec25.ToricCode.WalshDual

/-!
# The throat's MacWilliams is the toric code's transform

`RH.ThroatLattice.macwilliams` (2026-12-29) proved MacWilliams' identity with its own sign `sg2` and its own dual code
(the words `u` with `G u = 0`). The tree had the same Fourier analysis since 2026-12-25 in `RH.ToricCode.WalshDual`: the
tensor character `codeOn` (OpenAI's tensor power of the hole, `codeOn_eq_tpow`), its transform `walshOn`, and
`walshOn_indicator`, the transform of a linear code's indicator is `|C|` times the indicator of `perp C`. Here the two are
one:

* `sg2_dot_eq_codeOn`: `sg2 (a · x)` is `codeOn ℝ a x`.
* `mulVec_eq_zero_iff_mem_perp`: the dual code of `dualSum` is `perp` of the row space; **`dualSum_eq_perp`**.
* `sum_sg2_eq_walshOn`: the character sum `sum_sg2` is the transform of the constant `1`, the indicator of the whole space.

Beside them, on another pin and not in the build: ym_gap's `Z2Poisson.poisson` (the same transform over `ℝ` for a
matrix) and `FlatCode` (the `ℤ/2` partition function as a weight enumerator, its duality MacWilliams).
-/

set_option autoImplicit false

namespace RH.ThroatLattice

open RH.ToricCode Matrix

/-- **The throat's sign is the toric code's tensor character.** -/
theorem sg2_dot_eq_codeOn {ι : Type} [Fintype ι] (a x : ι → ZMod 2) : sg2 (a ⬝ᵥ x) = codeOn ℝ a x := by
  rw [codeOn_eq_ite]
  rfl

/-- **The dual code is the orthogonal code of the row space.** -/
theorem mulVec_eq_zero_iff_mem_perp {κ ι : Type} [Fintype κ] [Fintype ι] (G : Matrix κ ι (ZMod 2)) (u : ι → ZMod 2) :
    G *ᵥ u = 0 ↔ u ∈ perp (Submodule.span (ZMod 2) (Set.range G)) := by
  constructor
  · intro h x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      have := congrFun h k
      simpa [Matrix.mulVec, dotProduct] using this
    | zero => simp
    | add y z _ _ hy hz => simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hy, hz, add_zero]
    | smul c y _ hy => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hy, mul_zero]
  · intro h
    funext k
    have := h (G k) (Submodule.subset_span ⟨k, rfl⟩)
    simpa [Matrix.mulVec, dotProduct] using this

open Classical in
/-- **`dualSum` is the weight enumerator of `perp` of the row space.** -/
theorem dualSum_eq_perp {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι] (G : Matrix κ ι (ZMod 2)) (x y : ℝ) :
    dualSum G x y = ∑ u : ι → ZMod 2,
      if u ∈ perp (Submodule.span (ZMod 2) (Set.range G)) then ∏ i, (if u i = 0 then x else y) else 0 := by
  unfold dualSum
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : G *ᵥ u = 0
  · rw [if_pos h, if_pos ((mulVec_eq_zero_iff_mem_perp G u).1 h)]
  · rw [if_neg h, if_neg (fun h' => h ((mulVec_eq_zero_iff_mem_perp G u).2 h'))]

/-- **The character sum is the transform of the constant `1`.** -/
theorem sum_sg2_eq_walshOn {κ : Type} [Fintype κ] [DecidableEq κ] (u : κ → ZMod 2) :
    ∑ v : κ → ZMod 2, sg2 (v ⬝ᵥ u) = walshOn ℝ (fun _ => 1) u := by
  unfold walshOn
  exact Finset.sum_congr rfl fun v _ => by rw [one_mul, sg2_dot_eq_codeOn]

end RH.ThroatLattice
