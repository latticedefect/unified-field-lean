import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.BoostWick
import Vendor.Whole.Dec24.PlaneJoins.WallPlane
import Vendor.Whole.Dec22.HartnollAdelic.AE3Walls
import Vendor.Whole.Dec22.HartnollAdelic.UnterbergerTower
import Vendor.Whole.Dec18.TurokCmHartnollMp.LadderHoles
import Vendor.Whole.Dec18.TurokCmHartnollMp.GlobalHoles
import Vendor.Whole.Dec15.GlobalShtuka.GlobalShtuka
import Vendor.Whole.Dec15.HurwitzShtuka.HurwitzShtuka
import Vendor.Whole.Nov18.H4Fold.H4FoldClock
import Vendor.Whole.Dec24.GravityLaw.HoleBilliard

/-!
# The billiard walls `AE₃` are `A₁ ⊕ U`; the neighbour count of `E8` is a sum of boost traces

Tom, 2026-12-24: "then connect this to ther rest of lean please secach deeply in all parts of the tree e.g. vendor".
Found by a sweep of the whole tree (one Opus agent, briefed with the tree's hits; its statements were compiled outside
the tree and are checked here in the build).

* `a1`, `beta3`, **`dewitt_beta3`**: with `A₁` the form `2xy` on `ℚ`, a vector `(x, a, b)` of `A₁ ⊕ U` gives three scale
  factors, and the DeWitt form of `RH.WallLattice.dewitt` (Hartnoll–Yang's billiard, `Vendor/Whole/Dec22/HartnollAdelic/
  AE3Walls.lean`) is minus half the form of `A₁ ⊕ U`.
* `reflect3_0`, `reflect3_1`, **`two_walls_shear`**: two of the three wall reflections are the reflections of
  `RH.PlaneJoins.reflU` in `α` and `e − α`, so their product is the shear `shearE (−1)` (`reflU_reflU`), as for the
  M-theory walls (`balance_shear`).
* `ptU`, `beta3_ptU`, **`boost_ptU`**, **`shear_ptU`**: the point `x + iy` of the half plane is the vector `ptU x y`; the
  boost `boostU c⁻¹` is `z ↦ c z` and the shear by `w` is `z ↦ z + w`: the boost and shears of a neighbour step are the
  dilation and translations of the Hecke cosets on the half plane.
* **`e8_count`**: the number of neighbours of `E8` at `p` (`RH.GlobalHoles.e8Neighbours_eq_pairs`) is
  `p³ Σ_{j<4} 2 cosh (j log p)`, a sum of traces of boosts of rapidity `j log p`.
* `rapidity_arcosh`, `period_vec`, **`period_ne`**: the translation length `2 arcosh (trace/2)` of the boost is `2 log c`;
  the hole's closed path of `RH.GravityLaw.HoleBilliard` has period `2 log` of a Pell unit, and no multiple of it is a
  multiple of `log p` (`period_div_log_irrational`): the step's boost and the hole's cycle are two clocks.

Not here: the third wall of `AE₃`; a count for ranks 16 and 24 (`RH.LadderHoles.photonCount_pairs` has the pairs).
-/

open RH.D16Rung RH.AbsoluteShtuka Real
noncomputable section
namespace RH.PlaneJoins
/-- A1: form 2xy on ℚ -/
def a1 : LinearMap.BilinForm ℚ ℚ := LinearMap.mk₂ ℚ (fun x y => 2 * x * y) (by intros; ring) (by intros; simp; ring) (by intros; ring) (by intros; simp; ring)
theorem a1_apply (x y : ℚ) : a1 x y = 2 * x * y := rfl
/-- plane point (x,a,b) to the three scale factors -/
def beta3 (X : ℚ × ℚ × ℚ) : Fin 3 → ℝ := ![(X.1 : ℝ), X.2.2 - X.1, -X.2.1 - X.1]
theorem dewitt_beta3 (X) : RH.WallLattice.dewitt (beta3 X) = -((formU a1 X X : ℚ) : ℝ) / 2 := by
  obtain ⟨x, a, b⟩ := X
  simp [RH.WallLattice.dewitt, beta3, formU, a1_apply]; ring
theorem reflect3_0 (X) : RH.WallLattice.reflect3 (RH.WallLattice.wall3 0) (beta3 X) = beta3 (RH.PlaneJoins.reflU a1 (1, 0, 0) X) := by
  obtain ⟨x, a, b⟩ := X
  have hn : (RH.WallLattice.pairD 3 (RH.WallLattice.wall3 0) (RH.WallLattice.wall3 0) : ℝ) = 2 := by rw [RH.WallLattice.wall3_norm]; norm_num
  unfold RH.WallLattice.reflect3; rw [hn]
  funext i
  fin_cases i <;> simp [RH.WallLattice.on3, RH.WallLattice.wall3, beta3, RH.PlaneJoins.reflU, formU, a1_apply, Fin.sum_univ_three] <;> ring
theorem reflect3_1 (X) : RH.WallLattice.reflect3 (RH.WallLattice.wall3 1) (beta3 X) = beta3 (RH.PlaneJoins.reflU a1 (-1, 1, 0) X) := by
  obtain ⟨x, a, b⟩ := X
  have hn : (RH.WallLattice.pairD 3 (RH.WallLattice.wall3 1) (RH.WallLattice.wall3 1) : ℝ) = 2 := by rw [RH.WallLattice.wall3_norm]; norm_num
  unfold RH.WallLattice.reflect3; rw [hn]
  funext i
  fin_cases i <;> simp [RH.WallLattice.on3, RH.WallLattice.wall3, beta3, RH.PlaneJoins.reflU, formU, a1_apply, Fin.sum_univ_three] <;> ring
theorem two_walls_shear (X) : RH.WallLattice.reflect3 (RH.WallLattice.wall3 0) (RH.WallLattice.reflect3 (RH.WallLattice.wall3 1) (beta3 X)) = beta3 (shearE a1 (-1) X) := by
  rw [reflect3_1, reflect3_0, RH.PlaneJoins.reflU_reflU a1 (by rw [a1_apply]; norm_num)]
/-- the point x+iy with rational x, y -/
def ptU (x y : ℚ) : ℚ × ℚ × ℚ := (x / y, -(x ^ 2 + y ^ 2) / y, 1 / y)
theorem beta3_ptU (x y : ℚ) (hy : y ≠ 0) : beta3 (ptU x y) = RH.WallLattice.betaVec 1 x y := by
  have : (y : ℝ) ≠ 0 := by exact_mod_cast hy
  funext i; fin_cases i <;> simp [beta3, ptU, RH.WallLattice.betaVec, RH.Vesica.β₁, RH.Vesica.β₂, RH.Vesica.β₃] <;> field_simp <;> ring
theorem boost_ptU {c : ℚ} (hc : c ≠ 0) (x y : ℚ) (hy : y ≠ 0) : boostU c⁻¹ (ptU x y) = ptU (c * x) (c * y) := by
  simp only [ptU, boostU_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> field_simp
theorem shear_ptU (w x y : ℚ) (hy : y ≠ 0) : shearE a1 w (ptU x y) = ptU (x + w) y := by
  simp only [ptU, shearE_apply, a1_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> field_simp <;> ring

/-- neighbour counts as traces of the boost -/
theorem e8_count (p : ℕ) (hp : 0 < p) : (RH.GluedGenus.e8Neighbours p : ℝ) = (p : ℝ) ^ 3 * ∑ j ∈ Finset.range 4, 2 * cosh (j * log p) := by
  have h : (0:ℝ) < p := by exact_mod_cast hp
  rw [RH.GlobalHoles.e8Neighbours_eq_pairs]
  have e : ∀ j : ℕ, cosh (j * log p) = ((p:ℝ) ^ j + ((p:ℝ) ^ j)⁻¹) / 2 := fun j => by rw [← log_pow, cosh_log (by positivity)]
  simp only [e, Finset.sum_range_succ, Finset.sum_range_zero, RH.GlobalHoles.pairTrace]
  field_simp; ring
theorem period_ne (p : ℕ) (hp : p.Prime) (m n : ℤ) (hn : n ≠ 0) : (n : ℝ) * RH.GravityLaw.HoleBilliard.period hp ≠ m * log p := by
  intro h
  have hl : log (p:ℝ) ≠ 0 := (log_pos (by exact_mod_cast hp.one_lt)).ne'
  refine RH.GravityLaw.HoleBilliard.period_div_log_irrational hp hp.two_le ⟨(m : ℚ) / n, ?_⟩
  have : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  push_cast; field_simp; linarith
/-- arcosh form -/
theorem rapidity_arcosh {c : ℝ} (hc : 1 ≤ c) : 2 * arcosh ((c + c⁻¹) / 2) = 2 * log c := by
  rw [← cosh_log (by linarith), arcosh_cosh (log_nonneg hc)]
theorem period_vec {p : ℕ} (hp : p.Prime) : cosh (RH.GravityLaw.HoleBilliard.period hp) = (RH.GravityLaw.HoleBilliard.pellUnit hp ^ 2 + (RH.GravityLaw.HoleBilliard.pellUnit hp ^ 2)⁻¹) / 2 := by
  have h := RH.GravityLaw.HoleBilliard.one_lt_pellUnit hp
  rw [← cosh_log (by positivity), log_pow]; rfl
end RH.PlaneJoins
#print axioms RH.PlaneJoins.two_walls_shear
#print axioms RH.PlaneJoins.boost_ptU
#print axioms RH.PlaneJoins.beta3_ptU
#print axioms RH.PlaneJoins.shear_ptU
#print axioms RH.PlaneJoins.dewitt_beta3
#print axioms RH.PlaneJoins.e8_count
#print axioms RH.PlaneJoins.period_ne
#print axioms RH.PlaneJoins.period_vec
#print axioms RH.PlaneJoins.rapidity_arcosh
