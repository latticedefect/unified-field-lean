import Vendor.Whole.Jan01.PairWaves.Sky
import Vendor.Whole.Dec27.SeedShell.TenTriangles

/-!
# Twelve listeners hear the whole loss

What a wave carries off is added up over the whole sky (`EnergyLoss.lean`). How many listeners does it take to measure it, each of them counting only what comes from one direction?

* **`twelve_listen`**: twelve are enough, at the corners of an icosahedron: for every stress `M` the mean of `lam n M` over the twelve is its mean over the sky, exactly. The twelve are those of `RH.SeedShell.spot`, whole numbers of the golden field `ℤ[φ]`.
* **`six_axes`**: the six directions of the lattice's own axes are not. For one half of the pair's turn they give `5/4` of the sum over the sky, for the other `5/6`.

**Why.** `lam` is of the fourth degree in the direction. The turns that come from Hurwitz's 24 units leave a form of the fourth degree alone, `x⁴ + y⁴ + z⁴`; those of the icosahedron, over `ℤ[φ]`, leave none below the sixth.

**What it is for.** For a wide pair: there the delay across the source does not count, and `M` is one for all directions. The next orders need more listeners.

**Triviality check.** The twelve corners are a spherical 5-design, which is known; here it is a table over `ℤ[φ]`, and `sky_lam`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Real RH.SeedShell
attribute [-instance] Classical.decEq Classical.propDecidable

/-- A number of `ℤ[φ]`. -/
def gold (x : GoldenIcosian.Z2) : ℝ := x.1 + x.2 * goldenRatio

theorem gold_mul (x y : GoldenIcosian.Z2) : gold (GoldenIcosian.cm x y) = gold x * gold y := by
  simp only [gold, GoldenIcosian.cm]; push_cast
  linear_combination (-(x.2 : ℝ) * y.2) * goldenRatio_sq

/-- The coordinates of the twelve points. -/
def spot3 (v : Fin 12) (i : Fin 3) : GoldenIcosian.Z2 := ![(spot v).1, (spot v).2.1, (spot v).2.2] i

/-- The corners of the icosahedron, as directions. -/
def corner12 (v : Fin 12) (i : Fin 3) : ℝ := (√(2 + goldenRatio))⁻¹ * gold (spot3 v i)

def delta (i j : Fin 3) : ℤ := if i = j then 1 else 0

theorem spot_two : ∀ i j : Fin 3, ∑ v, GoldenIcosian.cm (spot3 v i) (spot3 v j) = (8 * delta i j, 4 * delta i j) := by decide +kernel

theorem spot_four : ∀ i j k l : Fin 3, ∑ v, GoldenIcosian.cm (GoldenIcosian.cm (spot3 v i) (spot3 v j)) (GoldenIcosian.cm (spot3 v k) (spot3 v l)) =
    (4 * (delta i j * delta k l + delta i k * delta j l + delta i l * delta j k), 4 * (delta i j * delta k l + delta i k * delta j l + delta i l * delta j k)) := by decide +kernel

theorem gold_sum {ι : Type*} (s : Finset ι) (f : ι → GoldenIcosian.Z2) : gold (∑ v ∈ s, f v) = ∑ v ∈ s, gold (f v) := by
  simp only [gold, Prod.fst_sum, Prod.snd_sum]; push_cast; rw [Finset.sum_mul, ← Finset.sum_add_distrib]

theorem delta_cast (i j : Fin 3) : (delta i j : ℝ) = one3 i j := by unfold delta one3; split_ifs <;> simp

theorem side_pos : 0 < 2 + goldenRatio := by have := goldenRatio_pos; linarith

theorem corner_two (i j : Fin 3) : ∑ v, corner12 v i * corner12 v j = 4 * one3 i j := by
  have s := Real.sq_sqrt side_pos.le
  have h := congrArg gold (spot_two i j)
  rw [gold_sum] at h
  simp only [gold_mul] at h
  have e : ∑ v, corner12 v i * corner12 v j = (√(2 + goldenRatio))⁻¹ ^ 2 * ∑ v, gold (spot3 v i) * gold (spot3 v j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by rw [corner12, corner12]; ring
  rw [e, h, inv_pow, s, gold]; push_cast; rw [delta_cast]
  have := side_pos.ne'
  field_simp; ring

theorem corner_four (i j k l : Fin 3) : ∑ v, corner12 v i * corner12 v j * (corner12 v k * corner12 v l) = 4 / 5 * (one3 i j * one3 k l + one3 i k * one3 j l + one3 i l * one3 j k) := by
  have s := Real.sq_sqrt side_pos.le
  have h := congrArg gold (spot_four i j k l)
  rw [gold_sum] at h
  simp only [gold_mul] at h
  have e : ∑ v, corner12 v i * corner12 v j * (corner12 v k * corner12 v l) = ((√(2 + goldenRatio))⁻¹ ^ 2) ^ 2 * ∑ v, gold (spot3 v i) * gold (spot3 v j) * (gold (spot3 v k) * gold (spot3 v l)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by rw [corner12, corner12, corner12, corner12]; ring
  rw [e, h, inv_pow, s, gold]; push_cast; simp only [delta_cast]
  have q : (2 + goldenRatio) ^ 2 = 5 * (1 + goldenRatio) := by linear_combination goldenRatio_sq
  have g0 : 1 + goldenRatio ≠ 0 := by have := goldenRatio_pos; positivity
  rw [inv_pow, q]; field_simp

/-- They are directions. -/
theorem corner_unit (v : Fin 12) : ∑ i, corner12 v i ^ 2 = 1 := by
  have s := Real.sq_sqrt side_pos.le
  have t : ∀ v, ∑ i, GoldenIcosian.cm (spot3 v i) (spot3 v i) = (2, 1) := by decide +kernel
  have h := congrArg gold (t v)
  rw [gold_sum] at h
  simp only [gold_mul] at h
  have e : ∑ i, corner12 v i ^ 2 = (√(2 + goldenRatio))⁻¹ ^ 2 * ∑ i, gold (spot3 v i) * gold (spot3 v i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [corner12]; ring
  rw [e, h, inv_pow, s, gold]; push_cast
  rw [one_mul]; exact inv_mul_cancel₀ side_pos.ne'

/-- **Twelve listeners hear the whole loss**: their mean is the mean over the sky. -/
theorem twelve_listen {M : Fin 3 → Fin 3 → ℝ} (hM : ∀ i j, M i j = M j i) : 4 * π * ((∑ v, lam (corner12 v) M) / 12) = sky fun n => lam n M := by
  have h10 := hM 1 0; have h20 := hM 2 0; have h21 := hM 2 1
  have e : ∀ n : Fin 3 → ℝ, lam n M = ((∑ i, ∑ j, M i j ^ 2) - (∑ i, M i i) ^ 2 / 2) + ((∑ p : Fin 3 × Fin 3, ((∑ i, M i i) * M p.1 p.2 - 2 * ∑ i, M i p.1 * M i p.2) * (n p.1 * n p.2)) + ∑ p : (Fin 3 × Fin 3) × Fin 3 × Fin 3, (M p.1.1 p.1.2 * M p.2.1 p.2.2 / 2) * (n p.1.1 * n p.1.2 * (n p.2.1 * n p.2.2))) := fun n => by
    simp only [lam, Fintype.sum_prod_type, Fin.sum_univ_three]; ring
  have a : ∑ v, lam (corner12 v) M = 12 * ((∑ i, ∑ j, M i j ^ 2) - (∑ i, M i i) ^ 2 / 2) + ((∑ p : Fin 3 × Fin 3, ((∑ i, M i i) * M p.1 p.2 - 2 * ∑ i, M i p.1 * M i p.2) * (4 * one3 p.1 p.2)) + ∑ p : (Fin 3 × Fin 3) × Fin 3 × Fin 3, (M p.1.1 p.1.2 * M p.2.1 p.2.2 / 2) * (4 / 5 * (one3 p.1.1 p.1.2 * one3 p.2.1 p.2.2 + one3 p.1.1 p.2.1 * one3 p.1.2 p.2.2 + one3 p.1.1 p.2.2 * one3 p.1.2 p.2.1))) := by
    simp only [e, Finset.sum_add_distrib]
    congr 1
    · simp; ring
    · congr 1
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum, corner_two]
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum, corner_four]
  rw [a, sky_lam hM]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, one3_table]
  rw [h10, h20, h21]; ring

/-- The six directions of the axes. -/
def axis6 (x : Fin 3 × Bool) (i : Fin 3) : ℝ := (if x.2 then 1 else -1) * one3 x.1 i

/-- **The lattice's own axes do not**: `5/4` for one half of the pair's turn, `5/6` for the other. -/
theorem six_axes : 4 * π * ((∑ x, lam (axis6 x) ![![1, 0, 0], ![0, -1, 0], ![0, 0, 0]]) / 6) = 5 / 4 * (sky fun n => lam n ![![1, 0, 0], ![0, -1, 0], ![0, 0, 0]]) ∧
    4 * π * ((∑ x, lam (axis6 x) ![![0, -1, 0], ![-1, 0, 0], ![0, 0, 0]]) / 6) = 5 / 6 * (sky fun n => lam n ![![0, -1, 0], ![-1, 0, 0], ![0, 0, 0]]) := by
  constructor
  · rw [sky_lam (by intro i j; fin_cases i <;> fin_cases j <;> simp)]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, lam, axis6, one3]; ring
  · rw [sky_lam (by intro i j; fin_cases i <;> fin_cases j <;> simp)]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, lam, axis6, one3]; ring

end RH.PairWaves

end

#print axioms RH.PairWaves.corner_unit
#print axioms RH.PairWaves.twelve_listen
#print axioms RH.PairWaves.six_axes
