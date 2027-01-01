import Vendor.Whole.Dec14.Jitterbug.Jitterbug
import Vendor.Whole.Dec30.ThesisDirac.OpenWays
import Vendor.Whole.Jan01.ThesisCh12.Numbers

/-!
# Springs on the jitterbug: Poisson's ratio is `1/3` at the cuboctahedron, and central springs are never incompressible

new-physics `fresh_start` 05:54–62; the second reading, item 5. The derivation chain (§9.2.5, L9.7) takes the FCC lattice to be
incompressible, Poisson's ratio `ν = 1/2`, to get the light bending of general relativity (work list line 679: "PARTLY /
WRONG"); the tree has the incompressible limit `RH.ThesisCh12.Numbers.poisson_incompressible`, `ν → 1/(d − 1)` as `K → ∞`.

**Central springs** of one stiffness along the vectors `v` of a star give the elastic tensor `C_ijkl = Σ_v v_i v_j v_k v_l`
(`stiff`, up to one factor), so `C₁₂ = C₄₄` (Cauchy's relation).

* **`stiff_P`**: for the jitterbug's twelve vertices `RH.Jitterbug.P t`: `C₁₁ = 4 + 4t⁴`, `C₁₂ = C₄₄ = 4t²`.
* **`isotropic_iff_design`**: the crystal is isotropic (Zener, `C₁₁ − C₁₂ = 2C₄₄`) exactly when `P t` is a spherical 4-design,
  the tree's `isDesign_four_iff`: `t = φ^{±1}`, the icosahedron.
* **`poisson_P`**: along an axis `ν = C₁₂/(C₁₁ + C₁₂) = t²/(1 + t² + t⁴)`: **`1/3` at the cuboctahedron** (`t = 1`, the FCC
  contacts), `1/4` at the icosahedron, `0` at the octahedron.
* **`central_poisson`**: on any 4-design in `d` dimensions `λ = μ`, so `ν = 1/(d + 1)`: `1/4` in three dimensions and, on the
  tree's 24 ways (`RH.ThesisDirac.ways_four`), `1/5` in four (`ways_poisson`).
* **`central_not_incompressible`**: `ν = 1/(d + 1)` is never `1/(d − 1)`: the bulk modulus of central springs is
  `(d + 2)/d` times the shear modulus (`central_bulk`), so `poisson_incompressible`'s limit `K → ∞` is not reached.

**What it teaches.** A lattice held by springs along its bonds cannot be incompressible: the ν = 1/2 of the chain needs forces
that are not central (angle-bending terms), and the same 4-design that makes the icosahedron isotropic fixes `ν = 1/(d + 1)`.

**Triviality.** Sums over twelve vectors and the isotropic Hooke law. New is the correction of the chain's `1/2`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.JitterbugSprings

open Real RH.Jitterbug
open scoped goldenRatio

/-- The elastic tensor of central springs along the vectors of `L`. -/
def stiff (L : List V3) (i j k l : Fin 3) : ℝ := (L.map fun v => v i * v j * v k * v l).sum

/-- **The jitterbug's elastic constants**: `C₁₁ = 4 + 4t⁴`, `C₁₂ = C₄₄ = 4t²`. -/
theorem stiff_P (t : ℝ) :
    stiff (P t) 0 0 0 0 = 4 + 4 * t ^ 4 ∧ stiff (P t) 0 0 1 1 = 4 * t ^ 2 ∧ stiff (P t) 0 1 0 1 = 4 * t ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [stiff, P, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

/-- **Isotropic exactly at the 4-designs**: Zener's `C₁₁ − C₁₂ = 2C₄₄` holds iff `P t` is a spherical 4-design. -/
theorem isotropic_iff_design {t : ℝ} (ht : 0 ≤ t) :
    stiff (P t) 0 0 0 0 - stiff (P t) 0 0 1 1 = 2 * stiff (P t) 0 1 0 1 ↔ IsDesign 4 (P t) := by
  obtain ⟨h1, h2, h3⟩ := stiff_P t
  rw [h1, h2, h3]
  rcases ht.lt_or_eq with hpos | h0
  · rw [isDesign_four_iff hpos.le, ← isDesign_five_iff hpos.le, isDesign_five_iff_seed hpos]
    have ht2 : 0 < t ^ 2 := by positivity
    have key : t ^ 2 + (t ^ 2)⁻¹ = (t ^ 4 + 1) / t ^ 2 := by field_simp
    rw [key, div_eq_iff ht2.ne']
    constructor <;> intro h <;> nlinarith
  · subst h0
    rw [isDesign_four_iff le_rfl]
    have h1 := inv_pos.2 goldenRatio_pos
    have h2 := goldenRatio_pos
    constructor
    · intro h; norm_num at h
    · rintro (h | h) <;> linarith

/-- Poisson's ratio of a cubic crystal along an axis. -/
def poissonCubic (c11 c12 : ℝ) : ℝ := c12 / (c11 + c12)

/-- It is the lateral strain per axial strain that leaves no lateral stress: `C₁₂ e + (C₁₁ + C₁₂)(−ν e) = 0`. -/
theorem poissonCubic_spec {c11 c12 : ℝ} (h : c11 + c12 ≠ 0) (e : ℝ) :
    c12 * e + (c11 + c12) * (-(poissonCubic c11 c12) * e) = 0 := by
  have h1 : poissonCubic c11 c12 * (c11 + c12) = c12 := div_mul_cancel₀ _ h
  linear_combination (-e) * h1

/-- **The jitterbug's Poisson ratio**: `t²/(1 + t² + t⁴)`. -/
theorem poisson_P (t : ℝ) : poissonCubic (stiff (P t) 0 0 0 0) (stiff (P t) 0 0 1 1) = t ^ 2 / (1 + t ^ 2 + t ^ 4) := by
  obtain ⟨h1, h2, -⟩ := stiff_P t
  rw [h1, h2, poissonCubic]
  have : (0 : ℝ) < 1 + t ^ 2 + t ^ 4 := by positivity
  rw [show 4 + 4 * t ^ 4 + 4 * t ^ 2 = 4 * (1 + t ^ 2 + t ^ 4) by ring, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]

/-- **`1/3` at the cuboctahedron, `1/4` at the icosahedron, `0` at the octahedron.** -/
theorem poisson_values :
    poissonCubic (stiff (P 1) 0 0 0 0) (stiff (P 1) 0 0 1 1) = 1 / 3 ∧
      poissonCubic (stiff (P φ) 0 0 0 0) (stiff (P φ) 0 0 1 1) = 1 / 4 ∧
      poissonCubic (stiff (P 0) 0 0 0 0) (stiff (P 0) 0 0 1 1) = 0 := by
  refine ⟨by rw [poisson_P]; norm_num, ?_, by rw [poisson_P]; norm_num⟩
  rw [poisson_P]
  have h2 : φ ^ 2 = φ + 1 := goldenRatio_sq
  have h4 : φ ^ 4 = 3 * φ + 2 := by nlinarith [h2]
  have hpos : 0 < φ + 1 := by linarith [goldenRatio_pos]
  rw [h2, h4, div_eq_iff (by nlinarith [goldenRatio_pos])]
  ring

/-! ## Isotropic central springs in `d` dimensions -/

/-- Poisson's ratio of an isotropic solid with Lamé constants `λ`, `μ` in `d` dimensions. -/
def poissonIso (d lam mu : ℝ) : ℝ := lam / ((d - 1) * lam + 2 * mu)

/-- It leaves no lateral stress: `λ(e + (d − 1)(−ν e)) + 2μ(−ν e) = 0`. -/
theorem poissonIso_spec {d lam mu : ℝ} (h : (d - 1) * lam + 2 * mu ≠ 0) (e : ℝ) :
    lam * (e + (d - 1) * (-(poissonIso d lam mu) * e)) + 2 * mu * (-(poissonIso d lam mu) * e) = 0 := by
  have h1 : poissonIso d lam mu * ((d - 1) * lam + 2 * mu) = lam := div_mul_cancel₀ _ h
  linear_combination (-e) * h1

/-- It is the tree's expression in the bulk modulus `K = λ + 2μ/d` (`RH.ThesisCh12.Numbers.poisson_incompressible`). -/
theorem poissonIso_eq_bulk {d lam mu : ℝ} (hd : d ≠ 0) :
    poissonIso d lam mu = (d * (lam + 2 * mu / d) - 2 * mu) / (d * (d - 1) * (lam + 2 * mu / d) + 2 * mu) := by
  unfold poissonIso
  have e1 : d * (lam + 2 * mu / d) - 2 * mu = d * lam := by field_simp; ring
  have e2 : d * (d - 1) * (lam + 2 * mu / d) + 2 * mu = d * ((d - 1) * lam + 2 * mu) := by field_simp; ring
  rw [e1, e2, mul_div_mul_left _ _ hd]

/-- **Central springs on a 4-design**: `λ = μ`, so `ν = 1/(d + 1)`. -/
theorem central_poisson {d lam : ℝ} (hl : lam ≠ 0) : poissonIso d lam lam = 1 / (d + 1) := by
  unfold poissonIso
  rw [show (d - 1) * lam + 2 * lam = (d + 1) * lam by ring, div_mul_cancel_right₀ hl, one_div]

/-- **Their bulk modulus is `(d + 2)/d` times the shear modulus**: never infinite. -/
theorem central_bulk {d lam : ℝ} (hd : d ≠ 0) : lam + 2 * lam / d = (d + 2) / d * lam := by field_simp

/-- **Central springs are never incompressible**: `1/(d + 1) ≠ 1/(d − 1)`. -/
theorem central_not_incompressible {d lam : ℝ} (hd : 1 < d) (hl : lam ≠ 0) : poissonIso d lam lam ≠ 1 / (d - 1) := by
  rw [central_poisson hl]
  intro h
  have h1 : d + 1 ≠ 0 := by linarith
  have h2 : d - 1 ≠ 0 := by linarith
  rw [div_eq_div_iff h1 h2] at h
  linarith

/-- **The 24 ways carry an isotropic elastic tensor with `λ = μ = 4`** (`RH.ThesisDirac.ways_four`). -/
theorem ways_isotropic (μ ν α β : Fin 4) :
    ((∑ v ∈ RH.ThesisDirac.ways, v μ * v ν * (v α * v β) : ℤ) : ℝ) =
      4 * ((if μ = ν then 1 else 0) * (if α = β then 1 else 0)) +
        4 * ((if μ = α then 1 else 0) * (if ν = β then 1 else 0) + (if μ = β then 1 else 0) * (if ν = α then 1 else 0)) := by
  rw [RH.ThesisDirac.ways_four]
  push_cast
  ring

/-- **On the 24 ways `ν = 1/5`**, and the chain's `1/2` is not reached. -/
theorem ways_poisson : poissonIso 4 4 4 = 1 / 5 ∧ poissonIso 4 4 4 ≠ 1 / (4 - 1) := by
  refine ⟨by rw [central_poisson (by norm_num)]; norm_num, central_not_incompressible (by norm_num) (by norm_num)⟩

end RH.JitterbugSprings
