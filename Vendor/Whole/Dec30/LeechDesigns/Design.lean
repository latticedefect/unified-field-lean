import Mathlib
import Vendor.Whole.Dec30.LeechDesigns.Count
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm14.Design.FromSharpness
import Vendor.Whole.Dec24.PackingJoins.DesignsGegenbauer

/-!
# The 196560 minimal vectors of `Λ` are a spherical 11-design (and not a 12-design)

Tom, 2026-12-30: "196560 minimal vectors as an 11-design". The fifth of six modules (`IsoTheta`, `Venkov`,
`MinShell`, `Count`, `Design`, `Lehmer`); the found-table is in `Lehmer.lean`.

**Route: the port's Bannai–Sloane theorem, then the tree's Delsarte equivalence.** In the port's terms the halved minimal
vectors `kissF = {x/√32 : x ∈ √8 Λ, x · x = 32}` (the tree's `RH.PackingJoins.leechPoint`, the points of its
`leechKissingCode`) are an `IsSphericalCode 24 _ (1/2)` (`kiss_isSphericalCode`, from `leechPoint_norm` and
`leechPoint_inner_le_half`: unit vectors, `⟨u, v⟩ = x · y / 32 ≤ 1/2` for `u ≠ v`) with `196560` points (`kiss_ncard`). Then:

* `gegenbauerDesign10_of_optimal` (BS81 Theorem 14 via LP sharpness: the Delsarte bound `f24(1)/a₀ = 196560` is attained, so
  the Gegenbauer double sums of degrees `1..10` vanish) and `gegenbauerDoubleSum24_eq_zero_of_antipodal_of_odd` (`kissF` is
  antipodal) give `IsGegenbauerDesign24 11 kissF` (**`kiss_gegenbauerDesign`**).
* The port's `Gegenbauer24 k` is the tree's `RH.GluedGenus.gegenbauer 11 k` at rational points (same three-term recursion,
  `lp_gegenbauer_eval`) divided by its value at `1` (`Gegenbauer24_eval`). With `⟨x/√32, y/√32⟩ = x · y / 32`
  (`leechPoint_inner`) the double sums are the tree's, so
  `minQ` (the minimal vectors of `√8 Λ` in `ℚ²⁴`) passes Delsarte's test, **`minQ_isDesignDelsarte`**, and
  `RH.PackingJoins.isDesign_iff_isDesignDelsarte` turns it into the moment form, **`minQ_isDesign : IsDesign 11 32 minQ`**:
  for every `k ≤ 11` and `u ∈ ℚ²⁴`, `Σ_{x ∈ minQ} (x · u)ᵏ = sphereMoment 24 k · 196560 · 32^{k/2} · (u · u)^{k/2}`.

Why this route and not `Venkov.lean`: Venkov gives the vanishing of every isotropic sum `Σ ℓ_a(v)ᵏ`. The port has the
harmonic side (the Fischer decomposition `Thm14.AdditionTheorem.exists_add_harm_add_mulR2Pk`, `IsHarmonicDesign24` over its
real `Harm k`, `finsetAvg_eq_sphereAvg_of_isHarmonicDesign24_Pk`), but no theorem says the complex isotropic powers `ℓ_aᵏ`
span `Harm k`, so the isotropic sums do not yet reach the moment form. The Bannai–Sloane route needs only the Gegenbauer
normalisation.

**Not a 12-design** (**`minQ_not_isDesign_twelve`**, **`minQ_isDesign_iff`**: `IsDesign t 32 minQ ↔ t ≤ 11`). A 12-design
in the moment form gives `Σ_x (x₀ + t x₁)¹² = c (1 + t²)⁶` for every rational `t`, hence as polynomials, hence at `t = i`,
where the right side is `0`; but `Re Σ (x₀ + i x₁)¹² = −9909043200` (`re_sum_minF`).

What it does not say: anything about other shells (they kill the isotropic weights of degree `≤ 11` by `Venkov.lean`; their
moment form is not derived here).

**Used by name.** `SPPort.SpherePacking.Dim24.Uniqueness.BS81.IsSphericalCode`,
`…BS81.Thm14.gegenbauerDesign10_of_optimal`, `…Thm14.IsGegenbauerDesign24`, `…Thm14.gegenbauerDoubleSum24`,
`…Thm14.BuildSteps.IsAntipodalFinset`, `…Thm14.BuildSteps.Design11.gegenbauerDoubleSum24_eq_zero_of_antipodal_of_odd`,
`…BS81.LP.gegenbauer`, `…LP.Gegenbauer24`, `…LP.Gegenbauer24_eval_one`; `RH.GluedGenus.IsDesign`, `IsDesignDelsarte`,
`gegenbauer`, `sphereMoment`; `RH.PackingJoins.isDesign_iff_isDesignDelsarte`; `RH.PackingJoins.leechPoint`,
`leechPoint_injective`, `leechPoint_inner`, `leechPoint_norm`, `leechPoint_inner_le_half` (`PackingJoins/LeechKissing.lean`);
`minF`, `card_minF`, `mem_minF`, `neg_mem_minF` (`MinShell.lean`); `re_sum_minF` (`Count.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.LeechDesigns

open RH.LeechLattice Finset
open SPPort.SpherePacking.Dim24.Uniqueness.BS81
open scoped RealInnerProductSpace

/-! ## 1. The kissing configuration in the port's terms -/

/-- The 196560 points of the kissing configuration: the minimal vectors under the tree's `leechPoint`, `x ↦ x/√32`. -/
def kissF : Finset (EuclideanSpace ℝ (Fin 24)) := minF.image RH.PackingJoins.leechPoint

theorem kiss_isSphericalCode : IsSphericalCode 24 (kissF : Set (EuclideanSpace ℝ (Fin 24))) (1 / 2 : ℝ) where
  finite := kissF.finite_toSet
  norm_one := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
    exact RH.PackingJoins.leechPoint_norm (mem_minF.1 hx).2
  inner_le := by
    intro u v hu hv huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    exact RH.PackingJoins.leechPoint_inner_le_half (mem_minF.1 hx) (mem_minF.1 hy) fun h => huv (by rw [h])

theorem kiss_card : kissF.card = 196560 := by
  rw [kissF, Finset.card_image_of_injective _ RH.PackingJoins.leechPoint_injective, card_minF]

theorem kiss_ncard : Set.ncard (kissF : Set (EuclideanSpace ℝ (Fin 24))) = 196560 := by
  rw [Set.ncard_coe_finset, kiss_card]

theorem kiss_toFinset : kiss_isSphericalCode.finite.toFinset = kissF := Finset.finite_toSet_toFinset kissF

theorem kiss_antipodal : Thm14.BuildSteps.IsAntipodalFinset kissF := by
  intro u hu
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
  refine Finset.mem_image.2 ⟨-x, neg_mem_minF hx, ?_⟩
  unfold RH.PackingJoins.leechPoint
  ext i
  simp

/-- **The port's Bannai–Sloane theorem on the Leech kissing configuration**: the Gegenbauer double sums of degrees
`1, …, 11` vanish. -/
theorem kiss_gegenbauerDesign : Thm14.IsGegenbauerDesign24 11 kissF := by
  intro k hk1 hk11
  rcases Nat.even_or_odd k with he | ho
  · have hk10 : k ≤ 10 := by
      obtain ⟨r, hr⟩ := he
      omega
    have h := Thm14.gegenbauerDesign10_of_optimal _ kiss_isSphericalCode kiss_ncard k hk1 hk10
    rwa [kiss_toFinset] at h
  · exact Thm14.BuildSteps.Design11.gegenbauerDoubleSum24_eq_zero_of_antipodal_of_odd k ho kissF kiss_antipodal

/-! ## 2. The port's Gegenbauer polynomials are the tree's -/

/-- The port's `gegenbauer 11 k` at a rational point is the tree's `gegenbauer 11 k` there. -/
theorem lp_gegenbauer_eval (q : ℚ) : ∀ k : ℕ,
    (LP.gegenbauer 11 k).eval (q : ℝ) = ((RH.GluedGenus.gegenbauer 11 k q : ℚ) : ℝ) ∧
      (LP.gegenbauer 11 (k + 1)).eval (q : ℝ) = ((RH.GluedGenus.gegenbauer 11 (k + 1) q : ℚ) : ℝ)
  | 0 => by
    refine ⟨by simp [LP.gegenbauer, RH.GluedGenus.gegenbauer], ?_⟩
    simp [LP.gegenbauer, RH.GluedGenus.gegenbauer]
  | k + 1 => by
    obtain ⟨h0, h1⟩ := lp_gegenbauer_eval q k
    refine ⟨h1, ?_⟩
    have hk : ((k : ℝ) + 2) ≠ 0 := by positivity
    simp only [LP.gegenbauer, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [h0, h1]
    simp only [RH.GluedGenus.gegenbauer]
    push_cast
    field_simp

theorem lp_gegenbauer_one_ne_zero (k : ℕ) : (LP.gegenbauer 11 k).eval (1 : ℝ) ≠ 0 := by
  intro h
  have h1 := LP.Gegenbauer24_eval_one k
  rw [LP.Gegenbauer24, Polynomial.eval_mul, Polynomial.eval_C] at h1
  change ((LP.gegenbauer 11 k).eval (1 : ℝ))⁻¹ * (LP.gegenbauer 11 k).eval (1 : ℝ) = 1 at h1
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

theorem Gegenbauer24_eval (k : ℕ) (t : ℝ) :
    (LP.Gegenbauer24 k).eval t = ((LP.gegenbauer 11 k).eval (1 : ℝ))⁻¹ * (LP.gegenbauer 11 k).eval t := by
  rw [LP.Gegenbauer24, Polynomial.eval_mul, Polynomial.eval_C]
  rfl

/-! ## 3. The tree's moment form -/

/-- The minimal vectors of `√8 Λ` in `ℚ²⁴`. -/
def minQ : Finset (Fin 24 → ℚ) := minF.image fun x i => (x i : ℚ)

theorem castQ_injective : Function.Injective fun (x : Fin 24 → ℤ) (i : Fin 24) => (x i : ℚ) := by
  intro x y h
  funext i
  have h' := congrFun h i
  simp only at h'
  exact_mod_cast h'

theorem dot_castQ (x y : Fin 24 → ℤ) : ((fun i => (x i : ℚ)) ⬝ᵥ fun i => (y i : ℚ)) = ((x ⬝ᵥ y : ℤ) : ℚ) := by
  simp [dotProduct]

theorem minQ_card : minQ.card = 196560 := by
  rw [minQ, Finset.card_image_of_injective _ castQ_injective, card_minF]

theorem minQ_norm (x : Fin 24 → ℚ) (hx : x ∈ minQ) : x ⬝ᵥ x = 32 := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  rw [dot_castQ, (mem_minF.1 hy).2]
  norm_num

/-- **Delsarte's test for the minimal vectors**, from the port's Bannai–Sloane theorem. -/
theorem minQ_isDesignDelsarte : RH.GluedGenus.IsDesignDelsarte 11 32 minQ := by
  intro k hk1 hk11
  have hG := kiss_gegenbauerDesign k hk1 hk11
  unfold Thm14.gegenbauerDoubleSum24 at hG
  rw [kissF, Finset.sum_image RH.PackingJoins.leechPoint_injective.injOn] at hG
  simp only [Finset.sum_image RH.PackingJoins.leechPoint_injective.injOn, RH.PackingJoins.leechPoint_inner,
    Gegenbauer24_eval] at hG
  simp only [← Finset.mul_sum] at hG
  have hG' : ∑ x ∈ minF, ∑ y ∈ minF, (LP.gegenbauer 11 k).eval (((x ⬝ᵥ y : ℤ) : ℝ) / 32) = 0 := by
    rcases mul_eq_zero.1 hG with h | h
    · exact absurd (inv_eq_zero.1 h) (lp_gegenbauer_one_ne_zero k)
    · exact h
  have hlam : ((24 : ℕ) : ℚ) / 2 - 1 = 11 := by norm_num
  rw [minQ, hlam, Finset.sum_image castQ_injective.injOn]
  simp only [Finset.sum_image castQ_injective.injOn, dot_castQ]
  have e : ∀ x y : Fin 24 → ℤ, (LP.gegenbauer 11 k).eval (((x ⬝ᵥ y : ℤ) : ℝ) / 32) =
      ((RH.GluedGenus.gegenbauer 11 k (((x ⬝ᵥ y : ℤ) : ℚ) / 32) : ℚ) : ℝ) := by
    intro x y
    rw [← (lp_gegenbauer_eval _ k).1]
    push_cast
    rfl
  simp only [e] at hG'
  exact_mod_cast hG'

/-- **The 196560 minimal vectors of the Leech lattice are a spherical 11-design**, in the tree's moment form: for every
`k ≤ 11` and every `u ∈ ℚ²⁴`, `Σ_{x ∈ minQ} (x · u)ᵏ = sphereMoment 24 k · |minQ| · 32^{k/2} · (u · u)^{k/2}`. -/
theorem minQ_isDesign : RH.GluedGenus.IsDesign 11 32 minQ :=
  (RH.PackingJoins.isDesign_iff_isDesignDelsarte (by norm_num) minQ_norm (by norm_num)).2 minQ_isDesignDelsarte

/-! ## 4. Not a 12-design -/

/-- A 12-design would make `Σ (x₀ + t x₁)¹² = c (1 + t²)⁶` for every rational `t`, hence at `t = i`, where it is `0`. -/
theorem minQ_not_isDesign_twelve : ¬ RH.GluedGenus.IsDesign 12 32 minQ := by
  intro h
  set c : ℚ := RH.GluedGenus.sphereMoment 24 12 * minQ.card * 32 ^ 6 with hc
  -- the polynomial identity in `t`
  have hpoly : ∑ x ∈ minF, (Polynomial.C ((x 0 : ℚ)) + Polynomial.C ((x 1 : ℚ)) * Polynomial.X) ^ 12 =
      Polynomial.C c * (1 + Polynomial.X ^ 2) ^ 6 := by
    apply Polynomial.funext
    intro t
    have ht := h 12 le_rfl (Pi.single 0 1 + Pi.single 1 t)
    have hs : ∑ x ∈ minQ, (x ⬝ᵥ (Pi.single 0 1 + Pi.single 1 t)) ^ 12 =
        ∑ x ∈ minF, ((fun i => (x i : ℚ)) ⬝ᵥ (Pi.single 0 1 + Pi.single 1 t)) ^ 12 := by
      rw [minQ, Finset.sum_image castQ_injective.injOn]
    rw [hs] at ht
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    have hdot : ∀ x : Fin 24 → ℤ, ((fun i => (x i : ℚ)) ⬝ᵥ (Pi.single 0 1 + Pi.single 1 t)) = (x 0 : ℚ) + (x 1 : ℚ) * t := by
      intro x
      simp [dotProduct, Pi.single_apply, Finset.sum_add_distrib, mul_add]
    have huu : ((Pi.single 0 1 + Pi.single 1 t : Fin 24 → ℚ) ⬝ᵥ (Pi.single 0 1 + Pi.single 1 t)) = 1 + t ^ 2 := by
      simp [dotProduct, Pi.single_apply, Finset.sum_add_distrib, add_mul, mul_add, sq]
    simp only [hdot, huu] at ht
    rw [ht, hc]
  -- evaluate at `t = i`
  have hi := congrArg (Polynomial.eval₂ (algebraMap ℚ ℂ) Complex.I) hpoly
  rw [Polynomial.eval₂_finsetSum] at hi
  simp only [Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X, Polynomial.eval₂_one, Complex.I_sq, add_neg_cancel, zero_pow (by norm_num : (6 : ℕ) ≠ 0),
    mul_zero] at hi
  have hz : ∀ x : Fin 24 → ℤ, (algebraMap ℚ ℂ (x 0 : ℚ) + algebraMap ℚ ℂ (x 1 : ℚ) * Complex.I) ^ 12 =
      GaussianInt.toComplex ((⟨x 0, x 1⟩ : GaussianInt) ^ 12) := by
    intro x
    rw [map_pow, GaussianInt.toComplex_def']
    simp
  rw [Finset.sum_congr rfl fun x _ => hz x, ← map_sum] at hi
  have h2 := congrArg Complex.re hi
  rw [← GaussianInt.intCast_re, re_sum_minF, Complex.zero_re] at h2
  norm_num at h2

/-- **`IsDesign t 32 minQ ↔ t ≤ 11`**: the minimal vectors are an 11-design and not a 12-design. -/
theorem minQ_isDesign_iff (t : ℕ) : RH.GluedGenus.IsDesign t 32 minQ ↔ t ≤ 11 := by
  constructor
  · intro h
    by_contra ht
    exact minQ_not_isDesign_twelve fun k hk u => h k (by omega) u
  · intro ht k hk u
    exact minQ_isDesign k (by omega) u

end RH.LeechDesigns
