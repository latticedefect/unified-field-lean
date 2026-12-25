import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.AE3Plane
import Vendor.Whole.Dec24.PlaneJoins.TriangleStar

/-!
# The billiard walls `AE₃` inside the `(2, 3, 7)` star, their Coxeter element, and the counts at 16, 24, 32

Tom, 2026-12-24: "yea you have a list deploy an agent for each to serach everything in the tree". This closes the two
things `AE3Plane` listed as not there (the third wall; the counts at ranks 16 and 24), and joins the billiard to the star
of `TriangleStar`.

* **`reflect3_2`**: the third wall of Hartnoll–Yang's billiard is the reflection `reflU a1` in `−(e + f)`; with
  `reflect3_0`, `reflect3_1` all three walls of `AE₃` are reflections of `A₁ ⊕ U`.
* `ae3In`, **`formU_ae3In`**, **`reflU_ae3In`**: for a root `θ` of `E₈` (norm 2), `(x, a, b) ↦ (x θ, a, b)` puts `A₁ ⊕ U`
  isometrically into `E₈ ⊕ U` and carries reflections to reflections.
* **`ae3_in_star`**: with `θ` the highest root, the three walls of `AE₃` are the highest root of `E₈` and the two vertices
  `4` and `3` of the `(2, 3, 7)` star (`starVertex_ext`); the DeWitt form of the billiard is minus half the star's form.
* `coxAE3`, **`coxAE3_golden`**, **`coxAE3_eigen`**, **`coxAE3_infinite_order`**: the product of the three wall
  reflections satisfies `(C + 1)(C² − 3C + 1) = 0`, has the eigenvalue `φ²` (the factor by which the `E₈` clock of
  `RH.Connect.H4Fold.clock_boost` stretches the physical length) and has infinite order. One wall has order 2, two walls
  are a shear (`two_walls_shear`), three walls a boost of rapidity `2 log φ`: the pattern of `walls_eight_nine_ten`.
* **`count_boosts`**: the neighbour counts at ranks 16, 24 and 32 (`RH.LadderHoles.photonCount_pairs`) are
  `p⁷ Σ_{j<8} 2 cosh (j log p)`, `p¹¹ Σ_{j<12} 2 cosh (j log p)`, `p¹⁵ Σ_{j<16} 2 cosh (j log p)`: sums of traces of
  boosts, as at rank 8 (`e8_count`).
-/

open RH.D16Rung RH.AbsoluteShtuka Real Matrix

noncomputable section

namespace RH.PlaneJoins

-- an imported port makes the classical instances global; `decide` needs the computable ones
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. The third wall -/

/-- **The third wall of the billiard is the reflection in `−(e + f)`.** -/
theorem reflect3_2 (X : ℚ × ℚ × ℚ) :
    RH.WallLattice.reflect3 (RH.WallLattice.wall3 2) (beta3 X) = beta3 (reflU a1 (0, -1, -1) X) := by
  obtain ⟨x, a, b⟩ := X
  have hn : (RH.WallLattice.pairD 3 (RH.WallLattice.wall3 2) (RH.WallLattice.wall3 2) : ℝ) = 2 := by
    rw [RH.WallLattice.wall3_norm]; norm_num
  unfold RH.WallLattice.reflect3
  rw [hn]
  funext i
  fin_cases i <;>
    simp [RH.WallLattice.on3, RH.WallLattice.wall3, beta3, reflU, formU, a1_apply, Fin.sum_univ_three] <;> ring

/-! ## 2. `A₁ ⊕ U` inside `E₈ ⊕ U` -/

/-- `(x, a, b) ↦ (x θ, a, b)`. -/
def ae3In (θ : Fin 8 → ℚ) : (ℚ × ℚ × ℚ) →ₗ[ℚ] ((Fin 8 → ℚ) × ℚ × ℚ) where
  toFun X := (X.1 • θ, X.2.1, X.2.2)
  map_add' X Y := by
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    show (X.1 + Y.1) • θ = X.1 • θ + Y.1 • θ
    module
  map_smul' c X := by
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    show (c * X.1) • θ = c • X.1 • θ
    module

theorem ae3In_apply (θ : Fin 8 → ℚ) (x a b : ℚ) : ae3In θ (x, a, b) = (x • θ, a, b) := rfl

/-- **For a root `θ` the map keeps the form**: `A₁ ⊕ U` is a sublattice of `E₈ ⊕ U`. -/
theorem formU_ae3In {θ : Fin 8 → ℚ} (hθ : cartanQ θ θ = 2) (X Y : ℚ × ℚ × ℚ) :
    formU cartanQ (ae3In θ X) (ae3In θ Y) = formU a1 X Y := by
  obtain ⟨x, a, b⟩ := X
  obtain ⟨y, a', b'⟩ := Y
  simp only [ae3In_apply, formU, a1_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hθ]
  ring

/-- **It carries reflections to reflections.** -/
theorem reflU_ae3In {θ : Fin 8 → ℚ} (hθ : cartanQ θ θ = 2) (r X : ℚ × ℚ × ℚ) :
    ae3In θ (reflU a1 r X) = reflU cartanQ (ae3In θ r) (ae3In θ X) := by
  unfold reflU
  rw [map_sub, map_smul, formU_ae3In hθ]

/-- The highest root has norm 2. -/
theorem highRoot_norm : cartanQ (RH.D16Rung.toQ 8 highRoot) (RH.D16Rung.toQ 8 highRoot) = 2 := by
  rw [cartanQ_apply]
  simp [dotProduct, mulVec, Fin.sum_univ_succ, cartanM, RH.Connect.Octavians.cartanE8, highRoot, toQ_apply]
  norm_num

/-- **The three walls of `AE₃` in the `(2, 3, 7)` star**: with `θ` the highest root of `E₈`, the walls `e − θ` and
`−(e + f)` are the vertices `4` and `3` of the star; the embedding keeps the form; and the DeWitt form of the billiard is
minus half the star's form. -/
theorem ae3_in_star :
    ae3In (RH.D16Rung.toQ 8 highRoot) (-1, 1, 0) = starVertex 4 ∧
      ae3In (RH.D16Rung.toQ 8 highRoot) (0, -1, -1) = starVertex 3 ∧
      (∀ X Y, starQB (starMapQ (ae3In (RH.D16Rung.toQ 8 highRoot) X))
        (starMapQ (ae3In (RH.D16Rung.toQ 8 highRoot) Y)) = formU a1 X Y) ∧
      ∀ X, RH.WallLattice.dewitt (beta3 X) =
        -((starQB (starMapQ (ae3In (RH.D16Rung.toQ 8 highRoot) X))
          (starMapQ (ae3In (RH.D16Rung.toQ 8 highRoot) X)) : ℚ) : ℝ) / 2 := by
  obtain ⟨h4, h3⟩ := starVertex_ext
  have hf : ∀ X Y, starQB (starMapQ (ae3In (RH.D16Rung.toQ 8 highRoot) X))
      (starMapQ (ae3In (RH.D16Rung.toQ 8 highRoot) Y)) = formU a1 X Y := fun X Y => by
    rw [starQB_starMapQ, formU_ae3In highRoot_norm]
  refine ⟨?_, ?_, hf, fun X => ?_⟩
  · rw [h4, ae3In_apply]
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    show (-1 : ℚ) • RH.D16Rung.toQ 8 highRoot = -RH.D16Rung.toQ 8 highRoot
    module
  · rw [h3, ae3In_apply]
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    show (0 : ℚ) • RH.D16Rung.toQ 8 highRoot = 0
    module
  · rw [hf, dewitt_beta3]

/-! ## 3. The Coxeter element of `AE₃` -/

/-- The Cartan matrix of `AE₃` over `ℤ` (`RH.WallLattice.cartanAE3`). -/
def cartanAE3Z : Matrix (Fin 3) (Fin 3) ℤ := !![2, -2, 0; -2, 2, -1; 0, -1, 2]

theorem cartanAE3Z_eq (i j : Fin 3) : (cartanAE3Z i j : ℚ) = RH.WallLattice.cartanAE3 i j := by
  fin_cases i <;> fin_cases j <;> simp [cartanAE3Z, RH.WallLattice.cartanAE3]

/-- The reflection in the wall `i`, on coordinates in the simple roots. -/
def reflAE3 (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ := 1 - Matrix.of fun a b => if a = i then cartanAE3Z i b else 0

/-- The product of the three wall reflections. -/
def coxAE3 : Matrix (Fin 3) (Fin 3) ℤ := reflAE3 0 * reflAE3 1 * reflAE3 2

theorem coxAE3_eq : coxAE3 = !![3, 0, -2; 2, 0, -1; 0, 1, -1] := by decide +kernel

/-- It keeps the form of `AE₃`. -/
theorem coxAE3_isometry : coxAE3ᵀ * cartanAE3Z * coxAE3 = cartanAE3Z := by decide +kernel

/-- **`(C + 1)(C² − 3C + 1) = 0`**: besides `−1`, the eigenvalues are the roots of `x² − 3x + 1`, which are `φ²` and
`φ⁻²`. -/
theorem coxAE3_golden : (coxAE3 + 1) * (coxAE3 ^ 2 - 3 * coxAE3 + 1) = 0 := by decide +kernel

/-- One wall has order 2, and the first two walls are a shear of the plane (`two_walls_shear`): `(s₀ s₁ − 1)³ = 0` with
`(s₀ s₁ − 1)² ≠ 0`, as for `shearE` (the vector moves `f`, and `f` moves `e`). -/
theorem walls_one_two :
    (∀ i, reflAE3 i * reflAE3 i = 1) ∧ (reflAE3 0 * reflAE3 1 - 1) ^ 3 = 0 ∧ (reflAE3 0 * reflAE3 1 - 1) ^ 2 ≠ 0 := by
  decide +kernel

/-- **The Coxeter element of the billiard has the eigenvalue `φ²`**, with eigenvector `(2φ², φ² + 1, 1)`: the factor of
the `E₈` clock (`RH.Connect.H4Fold.clock_boost`: `par (C v) = φ² par v`). -/
theorem coxAE3_eigen :
    coxAE3.map (Int.cast : ℤ → ℝ) *ᵥ ![2 * goldenRatio ^ 2, goldenRatio ^ 2 + 1, 1] =
      goldenRatio ^ 2 • ![2 * goldenRatio ^ 2, goldenRatio ^ 2 + 1, 1] := by
  have h := goldenRatio_sq
  rw [coxAE3_eq]
  funext i
  fin_cases i
  · simp [mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (-2 : ℝ) * h
  · simp [mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (-1 : ℝ) * h
  · simp [mulVec, dotProduct, Fin.sum_univ_three]

/-- The translation length of the billiard's Coxeter element: `φ²` is the boost of rapidity `2 log φ`. -/
theorem coxAE3_rapidity :
    cosh (2 * log goldenRatio) = (goldenRatio ^ 2 + (goldenRatio ^ 2)⁻¹) / 2 ∧
      goldenRatio ^ 2 + (goldenRatio ^ 2)⁻¹ = 3 := by
  have hφ := goldenRatio_pos
  have h := goldenRatio_sq
  have hlog : (2 : ℝ) * log goldenRatio = log (goldenRatio ^ 2) := by
    rw [log_pow]
    norm_num
  refine ⟨by rw [hlog, cosh_log (by positivity)], ?_⟩
  have h2 : goldenRatio ^ 2 * (3 - goldenRatio ^ 2) = 1 := by
    linear_combination (-(goldenRatio ^ 2 + goldenRatio - 1)) * h
  rw [← eq_inv_of_mul_eq_one_right h2]
  ring

/-- **Three walls: infinite order.** -/
theorem coxAE3_infinite_order (n : ℕ) (hn : n ≠ 0) : coxAE3 ^ n ≠ 1 := by
  intro h1
  set M : Matrix (Fin 3) (Fin 3) ℝ := coxAE3.map (Int.cast : ℤ → ℝ) with hM
  set v : Fin 3 → ℝ := ![2 * goldenRatio ^ 2, goldenRatio ^ 2 + 1, 1] with hv
  have hMv : M *ᵥ v = goldenRatio ^ 2 • v := coxAE3_eigen
  have hpow : ∀ k : ℕ, M ^ k *ᵥ v = (goldenRatio ^ 2) ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMv, smul_smul, ← pow_succ]
  have hn1 : M ^ n = 1 := by
    have : M = (Int.castRingHom ℝ).mapMatrix coxAE3 := rfl
    rw [this, ← map_pow, h1, map_one]
  have h2 := hpow n
  rw [hn1, Matrix.one_mulVec] at h2
  have hv2 : v 2 = 1 := by simp [hv]
  have h3 := congrFun h2 2
  rw [Pi.smul_apply, smul_eq_mul, hv2, mul_one] at h3
  have hφ : (1 : ℝ) < goldenRatio ^ 2 := by
    have := one_lt_goldenRatio
    nlinarith
  have h4 : (1 : ℝ) < (goldenRatio ^ 2) ^ n := one_lt_pow₀ hφ hn
  rw [← h3] at h4
  exact lt_irrefl _ h4

/-! ## 4. The counts at ranks 16, 24, 32 as traces of boosts -/

theorem pair_cosh {p : ℝ} (hp : 0 < p) (m k : ℕ) (hk : k ≤ m) :
    p ^ k + p ^ (2 * m - k) = p ^ m * (2 * cosh (((m - k : ℕ) : ℝ) * log p)) := by
  rw [← log_pow, cosh_log (by positivity)]
  have h1 : p ^ k = p ^ m / p ^ (m - k) := by
    rw [eq_div_iff (by positivity), ← pow_add]
    congr 1
    omega
  have h2 : p ^ (2 * m - k) = p ^ m * p ^ (m - k) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h1, h2]
  field_simp
  ring

/-- **The neighbour counts at ranks 16, 24 and 32 are sums of traces of boosts** of rapidity `j log p`. -/
theorem count_boosts (p : ℕ) (hp : 0 < p) :
    (RH.ShtukaFamily.photonCount 16 p : ℝ) = (p : ℝ) ^ 7 * ∑ j ∈ Finset.range 8, 2 * cosh (j * log p) ∧
      (RH.ShtukaFamily.photonCount 24 p : ℝ) = (p : ℝ) ^ 11 * ∑ j ∈ Finset.range 12, 2 * cosh (j * log p) ∧
      (RH.ShtukaFamily.photonCount 32 p : ℝ) = (p : ℝ) ^ 15 * ∑ j ∈ Finset.range 16, 2 * cosh (j * log p) := by
  have h : (0 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨h16, h24, h32⟩ := RH.LadderHoles.photonCount_pairs p
  have key : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((p : ℝ) ^ k + (p : ℝ) ^ (2 * m - k)) + ((p : ℝ) ^ m + (p : ℝ) ^ m) =
      (p : ℝ) ^ m * ∑ j ∈ Finset.range (m + 1), 2 * cosh (j * log p) := by
    intro m
    have h0 : (p : ℝ) ^ m + (p : ℝ) ^ m = (p : ℝ) ^ m * (2 * cosh (((0 : ℕ) : ℝ) * log p)) := by
      rw [Nat.cast_zero, zero_mul, cosh_zero]
      ring
    have hs : ∑ k ∈ Finset.range m, ((p : ℝ) ^ k + (p : ℝ) ^ (2 * m - k)) =
        (p : ℝ) ^ m * ∑ j ∈ Finset.range m, 2 * cosh (((j + 1 : ℕ) : ℝ) * log p) := by
      rw [Finset.mul_sum, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      have e : m - (m - 1 - j) = j + 1 := by omega
      rw [pair_cosh h m (m - 1 - j) (by omega), e]
    rw [hs, h0, Finset.sum_range_succ' (fun j => 2 * cosh ((j : ℝ) * log p)), mul_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [h16]
    exact key 7
  · rw [h24]
    exact key 11
  · rw [h32]
    exact key 15

end RH.PlaneJoins

end

#print axioms RH.PlaneJoins.reflect3_2
#print axioms RH.PlaneJoins.formU_ae3In
#print axioms RH.PlaneJoins.reflU_ae3In
#print axioms RH.PlaneJoins.highRoot_norm
#print axioms RH.PlaneJoins.ae3_in_star
#print axioms RH.PlaneJoins.cartanAE3Z_eq
#print axioms RH.PlaneJoins.coxAE3_eq
#print axioms RH.PlaneJoins.coxAE3_isometry
#print axioms RH.PlaneJoins.coxAE3_golden
#print axioms RH.PlaneJoins.walls_one_two
#print axioms RH.PlaneJoins.coxAE3_eigen
#print axioms RH.PlaneJoins.coxAE3_rapidity
#print axioms RH.PlaneJoins.coxAE3_infinite_order
#print axioms RH.PlaneJoins.pair_cosh
#print axioms RH.PlaneJoins.count_boosts
