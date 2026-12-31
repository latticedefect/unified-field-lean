import Vendor.Whole.Dec30.TreeStitch.HoleJoins
import Vendor.Whole.Dec25.HoleComplexTime.DoublingHole
import Vendor.Whole.Dec25.PenroseCollapse.Collapse

/-!
# Turok's two moduli as one hole, and Penrose's spin cost through the conjugate rapidity

* `landen_doubling`, `shape_isogenous`: the Legendre shape of the hole at complex time `iy` (`RH.HoleComplexTime.shape`,
  Turok's modulus) is Landen's transform (`RH.LandenJoin.landen`) of the square root of its shape at `2iy`, and the two
  Legendre curves are 2-isogenous (`RH.SheetSwap.phi2` of their `j`-invariants vanishes). Landen's step is DoublingHole's
  `τ ↦ 2τ`: the hole `(mY y, aY y)` has horizons `2 mY(2y)`, `2 aY(2y)` (`axis_kerr`), and `landen (r₋/r₊) = (a/M)²`
  (`RH.TreeStitch.HoleJoins.landen_horizons`).
* `spin_cost_conjRap`: the speed in Penrose's spin cost `M(γ − 1)` (`RH.PenroseCollapse.spin_cost`) is the twist share
  `a/M = tanh y*`, `y*` KerrPhase's conjugate rapidity (`RH.KerrPhase.conjRap`, the involution that swaps boost and twist), so
  `γ = cosh y*` and the cost is `M(cosh y* − 1)`, infinite at extremality.
-/

open Real

namespace RH.TreeStitch.HoleJoins2

open RH.HoleComplexTime in
/-- **Landen's step is the doubling of complex time**: `landen (√shape(2y)) = shape y`. -/
theorem landen_doubling {y : ℝ} (hy : 0 < y) :
    RH.LandenJoin.landen (Real.sqrt (shape (2 * y))) = shape y := by
  have hy2 : 0 < 2 * y := by positivity
  obtain ⟨pa2, -, pm2⟩ := pos_axis hy2
  obtain ⟨pa, -, pm⟩ := pos_axis hy
  have hs : Real.sqrt (shape (2 * y)) = aY (2 * y) / mY (2 * y) := by
    rw [shape_axis hy2, Real.sqrt_sq (by positivity)]
  obtain ⟨-, hrp, hrm⟩ := axis_kerr hy
  have hr : aY (2 * y) / mY (2 * y) = RH.KerrComplexTime.rm (mY y) (aY y) / RH.KerrComplexTime.rp (mY y) (aY y) := by
    rw [hrp, hrm]; field_simp
  rw [hs, hr, RH.TreeStitch.HoleJoins.landen_horizons (lt_axis hy).le pa.le pm, shape_axis hy]

open RH.HoleComplexTime in
/-- **The shapes at `iy` and `2iy` are 2-isogenous Legendre curves.** -/
theorem shape_isogenous {y : ℝ} (hy : 0 < y) :
    RH.SheetSwap.phi2 (RH.CMCorners.jLegendre (shape y)) (RH.CMCorners.jLegendre (shape (2 * y))) = 0 := by
  have hy2 : 0 < 2 * y := by positivity
  obtain ⟨pa2, -, pm2⟩ := pos_axis hy2
  have hs : Real.sqrt (shape (2 * y)) = aY (2 * y) / mY (2 * y) := by
    rw [shape_axis hy2, Real.sqrt_sq (by positivity)]
  have t0 : 0 < Real.sqrt (shape (2 * y)) := by rw [hs]; positivity
  have t1 : Real.sqrt (shape (2 * y)) < 1 := by rw [hs, div_lt_one pm2]; exact lt_axis hy2
  have hsh : 0 ≤ shape (2 * y) := by rw [shape_axis hy2]; positivity
  have h := RH.LandenJoin.landen_isogenous (K := ℝ) t0.ne' t1.ne (by linarith)
  rwa [landen_doubling hy, Real.sq_sqrt hsh] at h

/-- **Penrose's spin cost is a cosh of the conjugate rapidity**: `a/M = tanh y*` and the cost is `M(cosh y* − 1)`. -/
theorem spin_cost_conjRap {M a : ℝ} (h : a < M) (ha : 0 < a) :
    a / M = Real.tanh (RH.KerrPhase.conjRap (RH.KerrPhase.rap M a)) ∧
      RH.PenroseCollapse.cost (2 * M) M (Complex.I * a) (Complex.I * (-a : ℝ)) =
        M * (Real.cosh (RH.KerrPhase.conjRap (RH.KerrPhase.rap M a)) - 1) := by
  have hr := RH.KerrPhase.rap_pos h ha
  have h1 : a / M = Real.tanh (RH.KerrPhase.conjRap (RH.KerrPhase.rap M a)) := by
    rw [RH.KerrPhase.tanh_conjRap hr, RH.KerrPhase.spin_div_mass h ha]
  refine ⟨h1, ?_⟩
  rw [RH.PenroseCollapse.spin_cost h ha, h1]
  set u := RH.KerrPhase.conjRap (RH.KerrPhase.rap M a)
  have hc : 0 < Real.cosh u := Real.cosh_pos u
  have key : 1 - Real.tanh u ^ 2 = (Real.cosh u ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
    field_simp
    linarith [Real.cosh_sq_sub_sinh_sq u]
  rw [key, Real.sqrt_inv, Real.sqrt_sq hc.le, one_div, inv_inv]

end RH.TreeStitch.HoleJoins2

#print axioms RH.TreeStitch.HoleJoins2.landen_doubling
#print axioms RH.TreeStitch.HoleJoins2.shape_isogenous
#print axioms RH.TreeStitch.HoleJoins2.spin_cost_conjRap
