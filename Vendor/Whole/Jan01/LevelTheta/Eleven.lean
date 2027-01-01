import Vendor.Whole.Jan01.LevelTheta.FrickeSplit
import Vendor.Whole.Jan01.LevelTheta.Independence

/-!
# The eleven at 167: one class number in five places

`h(−167) = 11` (`RH.ThesisCh4.Cascade.class_numbers`) is, in the tree:
* the cells fixed by the Fricke permutation `frob167 = (4 6)(7 8)` (`RH.ThesisCh4.frob_fixed_eleven`);
* the orders with an element of norm 167, `√−167` (`Fricke.norm167_iff_fixed`);
* the reduced binary forms of discriminant `−167`, whose eleven weight-3 theta series are independent
  (`RH.LevelTheta.F167`, `independent_167`);
* `|tr W|` on the Brandt module at weight 2 (the permutation, `+11`) and at weight 4 (`−11`, `Fricke.fricke_trace_eq`): the
  sign turns with the weight because `√−167` acts on the trace-zero part by a half-turn.

So **`eleven`**: the `W = −1` part is `(15 − 11)/2 = 2`-dimensional at weight 2, and it is the golden plane
(`RH.Connect.BrandtGolden.frob_minus_space_vendored`); it is `(41 + 11)/2 = 26`-dimensional at weight 4 (`fricke_split`).
The thesis's matter bridge and its golden sector are the same sign of Fricke at two weights.
-/

set_option autoImplicit false

namespace RH.LevelTheta.Fricke

set_option maxRecDepth 100000 in
/-- **The eleven**, and the `W = −1` parts at weights 2 and 4. -/
theorem eleven :
    (Finset.univ.filter fun i : Fin 15 => RH.Connect.BrandtGolden.frob167 i = i).card = 11 ∧
      (Finset.univ.filter fun i : Fin 15 => (shellH i 1).Nonempty).card = 11 ∧
      RH.Gross23.hurwitz12 167 = 12 * 11 ∧
      (∀ i : Fin 11, 4 * (RH.LevelTheta.F167 i).1 * (RH.LevelTheta.F167 i).2.2 - (RH.LevelTheta.F167 i).2.1 ^ 2 = 167) ∧
      LinearIndependent ℂ RH.LevelTheta.theta167 ∧
      (∀ v : Fin 15 → ℚ, (∀ i, v (RH.Connect.BrandtGolden.frob167 i) = -v i) ↔
        ∃ a b : ℚ, v = fun i => a * (RH.Connect.BrandtGolden.gold1 i : ℚ) + b * (RH.Connect.BrandtGolden.gold2 i : ℚ)) ∧
      (15 - 11) / 2 = 2 ∧ trW12 1 = 167 * (12 * (-11)) ∧ 167 * tr12 1 - trW12 1 = 24 * 167 * 26 := by
  have hset : (Finset.univ.filter fun i : Fin 15 => (shellH i 1).Nonempty) =
      Finset.univ.filter fun i : Fin 15 => RH.Connect.BrandtGolden.frob167 i = i := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact norm167_iff_fixed i
  refine ⟨RH.ThesisCh4.frob_fixed_eleven, by rw [hset]; exact RH.ThesisCh4.frob_fixed_eleven,
    RH.ThesisCh4.Cascade.class_numbers.1, RH.LevelTheta.F167_D, RH.LevelTheta.independent_167,
    RH.Connect.BrandtGolden.frob_minus_space_vendored, by norm_num, fricke_traces.1, fricke_split.1.1⟩

end RH.LevelTheta.Fricke
