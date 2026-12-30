import Vendor.Whole.Dec27.SeedShell.ShellFiftyFive

/-!
# The fold on real points, and E₈'s covering radius: the ground for Euclid in the icosians

Tom, 2026-12-30: "Every prime of ℤ[φ]", "Aim at 120 (N π + 1) for every prime π of ℤ[φ], starting from the two over 11".

The count `120 (N π + 1)` at every prime follows the route of Jacobi's count for the Hurwitz order in the tree
(`RH.DLadder.Four.card_S_prime_vendored`, `Vendor/Nov02/DLadderFour.lean`): Euclid, Bezout, the cover, the residue map to
`M₂(𝔽_q)`. Euclid in the icosians rests on `E₈`: this file is its ground.

**What was there**, used by name: Moxness's fold `RH.Connect.H4Fold.topQ`, `foldMat`, `fold_real` (the icosian read at `t`
is `t/2` times the fold), `toSRE` (doubled coordinates), `sreR`, `toSRE_norm`, `fold_even`, `sre_roots_perm` (the roots of
`E₈` in doubled coordinates are the 112 of `D₈` and the 128 half vectors), `topQ_add`, `topQ_smul`; `GoldenIcosian.R_twice_vendored`.

* `G t x = (t/2) · topQ t x`: the fold of a real point read at `t`; `G_lattice`: at a lattice point it is the icosian read at `t`.
* **`twisted_real`**: `5 |x|² = 2(3 − φ) |G_φ x|² + 2(2 + φ) |G_ψ x|²` for every real `x`, the twisted trace off the lattice.
  `norm_product_le`: so `|G_φ x|² |G_ψ x|² ≤ (5/16) |x|⁴`.
* `Lfold`, **`Lfold_bijective`**: `x ↦ (G_φ x, G_ψ x)` is a linear bijection `ℝ⁸ ≅ ℍ × ℍ`.
* `DE8`, **`rounding`**: every real point is within squared distance `3/2` of `E₈` (in doubled coordinates `2E₈`: all even or all odd,
  sum divisible by 4); **`DE8_range`**: every such vector is `toSRE v` of a lattice vector `v`.

**What it teaches.** The icosians sit in `ℍ × ℍ` (the two real places of `ℚ(√5)`) as `E₈` sits in `ℝ⁸`, and the twisted trace is the
same identity on and off the lattice. `E₈` covers space within `3/2` of its minimal norm `2` (its true covering radius is `1`; `3/2`
is what the parity of the two cosets gives with one coordinate fixed), and that is enough: the field norm of the remainder is at most
`(5/16)(3/2)² = 45/64 < 1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.IcosianPrimes

open Real GoldenIcosian RH.Connect.H4Fold Matrix CartanMatrix
open scoped goldenRatio

/-! ### The fold of a real point -/

/-- The fold of a real point `x` (standard coordinates) read at `t`. -/
def G (t : ℝ) (x : Fin 8 → ℝ) : Quaternion ℝ := (t / 2) • topQ t x

theorem G_add (t : ℝ) (x y : Fin 8 → ℝ) : G t (x + y) = G t x + G t y := by
  rw [G, G, G, topQ_add, smul_add]

theorem G_smul (t c : ℝ) (x : Fin 8 → ℝ) : G t (c • x) = c • G t x := by
  rw [G, G, topQ_smul, smul_comm]

theorem G_sub (t : ℝ) (x y : Fin 8 → ℝ) : G t (x - y) = G t x - G t y := by
  have h := G_add t (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- At a lattice point the fold read at `t` is the icosian read at `t`. -/
theorem G_lattice (t : ℝ) (ht : t ^ 2 = t + 1) (v : Fin 8 → ℤ) : G t (sreR v) = R t (foldZ (toSRE v)).half := by
  have h1 := R_twice_vendored t (foldZ (toSRE v)).half
  rw [fold_even, fold_real t ht] at h1
  have h2 : (fun i => (toSRE v i : ℝ)) = (2 : ℝ) • sreR v := by
    funext i; simp [sreR]; ring
  rw [h2, topQ_smul, smul_smul] at h1
  rw [G]
  have h4 : (2 : ℝ) • ((t / 2) • topQ t (sreR v)) = (2 : ℝ) • R t (foldZ (toSRE v)).half := by
    rw [smul_smul, ← h1]; congr 1; ring
  exact smul_right_injective (Quaternion ℝ) two_ne_zero h4

/-! ### The twisted trace off the lattice -/

/-- **The twisted trace for every real point**: `5 |x|² = 2(3 − φ) |G_φ x|² + 2(2 + φ) |G_ψ x|²`. -/
theorem twisted_real (x : Fin 8 → ℝ) :
    5 * ∑ k, x k ^ 2 = 2 * (3 - φ) * Quaternion.normSq (G φ x) + 2 * (2 + φ) * Quaternion.normSq (G ψ x) := by
  rw [← one_sub_goldenConj, G, G, Quaternion.normSq_smul, Quaternion.normSq_smul]
  simp only [Quaternion.normSq_def', topQ_re, topQ_imI, topQ_imJ, topQ_imK, foldMat,
    Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val]
  linear_combination ((-4) * x 7 ^ 2 + (-4) * x 6 ^ 2 + (-4) * x 5 ^ 2 + (-5) * x 4 ^ 2 + (2) * x 3 * x 7 + (-4) * x 3 ^ 2 + (2) * x 2 * x 6 + (-4) * x 2 ^ 2 + (2) * x 1 * x 5 + (-4) * x 1 ^ 2 + (-4) * x 0 ^ 2 + (5/2) * φ * x 7 ^ 2 + (2) * φ * x 6 * x 7 + (5/2) * φ * x 6 ^ 2 + (2) * φ * x 5 * x 7 + (2) * φ * x 5 * x 6 + (5/2) * φ * x 5 ^ 2 + (5) * φ * x 4 ^ 2 + (-5) * φ * x 3 * x 7 + (2) * φ * x 3 * x 6 + (-2) * φ * x 3 * x 5 + (5/2) * φ * x 3 ^ 2 + (-2) * φ * x 2 * x 7 + (-5) * φ * x 2 * x 6 + (2) * φ * x 2 * x 5 + (-2) * φ * x 2 * x 3 + (5/2) * φ * x 2 ^ 2 + (2) * φ * x 1 * x 7 + (-2) * φ * x 1 * x 6 + (-5) * φ * x 1 * x 5 + (-2) * φ * x 1 * x 3 + (-2) * φ * x 1 * x 2 + (5/2) * φ * x 1 ^ 2 + (1/2) * φ * x 0 ^ 2 + (-5/2) * φ ^ 2 * x 7 ^ 2 + (-2) * φ ^ 2 * x 6 * x 7 + (-5/2) * φ ^ 2 * x 6 ^ 2 + (-2) * φ ^ 2 * x 5 * x 7 + (-2) * φ ^ 2 * x 5 * x 6 + (-5/2) * φ ^ 2 * x 5 ^ 2 + (-17/2) * φ ^ 2 * x 4 ^ 2 + (5) * φ ^ 2 * x 3 * x 7 + (-2) * φ ^ 2 * x 3 * x 6 + (2) * φ ^ 2 * x 3 * x 5 + (-5/2) * φ ^ 2 * x 3 ^ 2 + (2) * φ ^ 2 * x 2 * x 7 + (5) * φ ^ 2 * x 2 * x 6 + (-2) * φ ^ 2 * x 2 * x 5 + (2) * φ ^ 2 * x 2 * x 3 + (-5/2) * φ ^ 2 * x 2 ^ 2 + (-2) * φ ^ 2 * x 1 * x 7 + (2) * φ ^ 2 * x 1 * x 6 + (5) * φ ^ 2 * x 1 * x 5 + (2) * φ ^ 2 * x 1 * x 3 + (2) * φ ^ 2 * x 1 * x 2 + (-5/2) * φ ^ 2 * x 1 ^ 2 + (2) * φ ^ 2 * x 0 * x 4 + (-1/2) * φ ^ 2 * x 0 ^ 2 + (7) * φ ^ 3 * x 4 ^ 2 + (-4) * φ ^ 3 * x 0 * x 4 + (-7/2) * φ ^ 4 * x 4 ^ 2 + (2) * φ ^ 4 * x 0 * x 4) * goldenRatio_sq

theorem normSq_G_nonneg (t : ℝ) (x : Fin 8 → ℝ) : 0 ≤ Quaternion.normSq (G t x) := Quaternion.normSq_nonneg

/-- **The product of the two squared lengths is at most `(5/16) |x|⁴`.** -/
theorem norm_product_le (x : Fin 8 → ℝ) :
    Quaternion.normSq (G φ x) * Quaternion.normSq (G ψ x) ≤ 5 / 16 * (∑ k, x k ^ 2) ^ 2 := by
  have h := twisted_real x
  have ha := normSq_G_nonneg φ x
  have hb := normSq_G_nonneg ψ x
  set a := Quaternion.normSq (G φ x)
  set b := Quaternion.normSq (G ψ x)
  set S := ∑ k, x k ^ 2
  have hαβ : (2 * (3 - φ)) * (2 * (2 + φ)) = 20 := by linear_combination (-4 : ℝ) * goldenRatio_sq
  have e1 : (2 * (3 - φ) * a + 2 * (2 + φ) * b) ^ 2 =
      (2 * (3 - φ) * a - 2 * (2 + φ) * b) ^ 2 + 4 * ((2 * (3 - φ)) * (2 * (2 + φ))) * (a * b) := by ring
  rw [hαβ, ← h] at e1
  have key : 0 ≤ (2 * (3 - φ) * a - 2 * (2 + φ) * b) ^ 2 := sq_nonneg _
  have e2 : (5 * S) ^ 2 = 25 * S ^ 2 := by ring
  linarith

/-! ### The fold is a linear bijection `ℝ⁸ ≅ ℍ × ℍ` -/

/-- The fold at both places. -/
def Lfold : (Fin 8 → ℝ) →ₗ[ℝ] Quaternion ℝ × Quaternion ℝ where
  toFun x := (G φ x, G ψ x)
  map_add' x y := by rw [G_add, G_add]; rfl
  map_smul' c x := by rw [G_smul, G_smul]; rfl

theorem Lfold_injective : Function.Injective Lfold := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h1 : G φ x = 0 := congrArg Prod.fst hx
  have h2 : G ψ x = 0 := congrArg Prod.snd hx
  have h := twisted_real x
  rw [h1, h2, map_zero, mul_zero, mul_zero, add_zero] at h
  have hs : ∑ k, x k ^ 2 = 0 := by linarith
  funext k
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).1 hs k (Finset.mem_univ k)
  simpa using this

/-- **The fold is a linear bijection.** -/
theorem Lfold_bijective : Function.Bijective Lfold := by
  refine ⟨Lfold_injective, ?_⟩
  have hd : Module.finrank ℝ (Fin 8 → ℝ) = Module.finrank ℝ (Quaternion ℝ × Quaternion ℝ) := by
    rw [Module.finrank_fin_fun, Module.finrank_prod, Quaternion.finrank_eq_four]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 Lfold_injective

/-! ### `E₈` covers space within `3/2` -/

/-- The doubled lattice `2E₈` in Moxness's coordinates: all even or all odd, with sum divisible by 4. -/
def DE8 (w : Fin 8 → ℤ) : Prop := ((∀ k, 2 ∣ w k) ∨ (∀ k, ¬ 2 ∣ w k)) ∧ 4 ∣ ∑ k, w k

theorem near_half (d : ℝ) (hd : |d| ≤ 1 / 2) : d ^ 2 + (1 / 2 - |d|) ^ 2 ≤ 1 / 4 := by
  have h0 := abs_nonneg d
  have hsq : d ^ 2 = |d| ^ 2 := (sq_abs d).symm
  nlinarith

theorem sign_sq (d : ℝ) :
    (d - ((if 0 ≤ d then 1 else -1 : ℤ) : ℝ) / 2) ^ 2 = (1 / 2 - |d|) ^ 2 ∧
    (d - ((if 0 ≤ d then 1 else -1 : ℤ) : ℝ)) ^ 2 = (1 - |d|) ^ 2 ∧
    (d + ((if 0 ≤ d then 1 else -1 : ℤ) : ℝ) / 2) ^ 2 = (1 / 2 + |d|) ^ 2 := by
  split_ifs with h
  · rw [abs_of_nonneg h]; push_cast; refine ⟨by ring, by ring, by ring⟩
  · rw [abs_of_neg (lt_of_not_ge h)]; push_cast; refine ⟨by ring, by ring, by ring⟩

theorem sign_cases (d : ℝ) : (if 0 ≤ d then 1 else -1 : ℤ) = 1 ∨ (if 0 ≤ d then 1 else -1 : ℤ) = -1 := by
  split_ifs <;> simp

theorem parity_A (r : Fin 8 → ℤ) (s0 : ℤ) (hs0 : s0 = 1 ∨ s0 = -1) :
    DE8 (fun k => 2 * r k + if k = 0 then (if 2 ∣ ∑ k, r k then 0 else 2 * s0) else 0) := by
  refine ⟨Or.inl fun k => ?_, ?_⟩
  · dsimp only
    split_ifs <;> omega
  · simp only [Fin.sum_univ_eight] at *
    simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]
    split_ifs <;> omega

theorem parity_B (r s : Fin 8 → ℤ) (hs : ∀ k, s k = 1 ∨ s k = -1) :
    DE8 (fun k => 2 * r k + s k - if k = 0 then (if 4 ∣ ∑ k, (2 * r k + s k) then 0 else 2 * s 0) else 0) := by
  have h0 := hs 0
  refine ⟨Or.inr fun k => ?_, ?_⟩
  · have hk := hs k
    dsimp only
    split_ifs <;> omega
  · have h1 := hs 1; have h2 := hs 2; have h3 := hs 3; have h4 := hs 4; have h5 := hs 5; have h6 := hs 6
    have h7 := hs 7
    simp only [Fin.sum_univ_eight] at *
    simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]
    split_ifs <;> omega

/-- **`E₈` covers space within `3/2`**: every real point is within squared distance `3/2` of a point of `E₈` (in doubled coordinates, a
vector of `2E₈`). Round to the integers and to the half-integers; fix the parity of each with the coordinate `0`; the two errors add up
to at most `3`. -/
theorem rounding (x : Fin 8 → ℝ) : ∃ w : Fin 8 → ℤ, DE8 w ∧ ∑ k, (x k - (w k : ℝ) / 2) ^ 2 ≤ 3 / 2 := by
  set r : Fin 8 → ℤ := fun k => round (x k) with hr
  set d : Fin 8 → ℝ := fun k => x k - r k with hdd
  have hd : ∀ k, |d k| ≤ 1 / 2 := fun k => abs_sub_round (x k)
  set s : Fin 8 → ℤ := fun k => if 0 ≤ d k then 1 else -1 with hs
  have hs1 : ∀ k, s k = 1 ∨ s k = -1 := fun k => sign_cases (d k)
  set fA : ℤ := if 2 ∣ ∑ k, r k then 0 else 2 * s 0 with hfA
  set wA : Fin 8 → ℤ := fun k => 2 * r k + if k = 0 then fA else 0 with hwA
  set fB : ℤ := if 4 ∣ ∑ k, (2 * r k + s k) then 0 else 2 * s 0 with hfB
  set wB : Fin 8 → ℤ := fun k => 2 * r k + s k - if k = 0 then fB else 0 with hwB
  have hx : ∀ k, x k = r k + d k := fun k => by simp [hdd]
  -- the errors coordinate by coordinate
  have eA : ∀ k, k ≠ 0 → (x k - (wA k : ℝ) / 2) ^ 2 = d k ^ 2 := fun k hk => by
    simp only [hwA, if_neg hk, add_zero]; push_cast; rw [hx k]; ring
  have eB : ∀ k, k ≠ 0 → (x k - (wB k : ℝ) / 2) ^ 2 = (1 / 2 - |d k|) ^ 2 := fun k hk => by
    simp only [hwB, if_neg hk, sub_zero]; push_cast; rw [hx k, ← (sign_sq (d k)).1]; simp only [hs]; ring
  have eA0 : (x 0 - (wA 0 : ℝ) / 2) ^ 2 ≤ d 0 ^ 2 + (1 - 2 * |d 0|) := by
    have h0 := hd 0
    simp only [hwA, if_pos rfl]; push_cast; rw [hx 0]
    by_cases h : 2 ∣ ∑ k, r k
    · simp only [hfA, if_pos h]; push_cast
      have : (r 0 + d 0 - (2 * r 0 + 0) / 2 : ℝ) = d 0 := by ring
      rw [this]; linarith
    · simp only [hfA, if_neg h]; push_cast
      have : (r 0 + d 0 - (2 * r 0 + 2 * (s 0 : ℝ)) / 2 : ℝ) = d 0 - s 0 := by ring
      rw [this, show ((s 0 : ℤ) : ℝ) = ((if 0 ≤ d 0 then 1 else -1 : ℤ) : ℝ) from rfl, (sign_sq (d 0)).2.1]
      have hsq : d 0 ^ 2 = |d 0| ^ 2 := (sq_abs _).symm
      nlinarith
  have eB0 : (x 0 - (wB 0 : ℝ) / 2) ^ 2 ≤ (1 / 2 - |d 0|) ^ 2 + 2 * |d 0| := by
    have h0 := abs_nonneg (d 0)
    simp only [hwB, if_pos rfl]; push_cast; rw [hx 0]
    by_cases h : 4 ∣ ∑ k, (2 * r k + s k)
    · simp only [hfB, if_pos h]; push_cast
      have : (r 0 + d 0 - (2 * r 0 + (s 0 : ℝ) - 0) / 2 : ℝ) = d 0 - (s 0 : ℝ) / 2 := by ring
      rw [this, show ((s 0 : ℤ) : ℝ) = ((if 0 ≤ d 0 then 1 else -1 : ℤ) : ℝ) from rfl, (sign_sq (d 0)).1]
      linarith
    · simp only [hfB, if_neg h]; push_cast
      have : (r 0 + d 0 - (2 * r 0 + (s 0 : ℝ) - 2 * (s 0 : ℝ)) / 2 : ℝ) = d 0 + (s 0 : ℝ) / 2 := by ring
      rw [this, show ((s 0 : ℤ) : ℝ) = ((if 0 ≤ d 0 then 1 else -1 : ℤ) : ℝ) from rfl, (sign_sq (d 0)).2.2]
      nlinarith
  -- the two totals
  have tA : ∑ k, (x k - (wA k : ℝ) / 2) ^ 2 ≤ ∑ k, d k ^ 2 + (1 - 2 * |d 0|) := by
    simp only [Fin.sum_univ_eight]
    rw [eA 1 (by decide), eA 2 (by decide), eA 3 (by decide), eA 4 (by decide), eA 5 (by decide), eA 6 (by decide),
      eA 7 (by decide)]
    linarith
  have tB : ∑ k, (x k - (wB k : ℝ) / 2) ^ 2 ≤ ∑ k, (1 / 2 - |d k|) ^ 2 + 2 * |d 0| := by
    simp only [Fin.sum_univ_eight]
    rw [eB 1 (by decide), eB 2 (by decide), eB 3 (by decide), eB 4 (by decide), eB 5 (by decide), eB 6 (by decide),
      eB 7 (by decide)]
    linarith
  have tS : ∑ k, d k ^ 2 + ∑ k, (1 / 2 - |d k|) ^ 2 ≤ 2 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ k, (d k ^ 2 + (1 / 2 - |d k|) ^ 2) ≤ ∑ _k : Fin 8, (1 / 4 : ℝ) :=
          Finset.sum_le_sum fun k _ => near_half (d k) (hd k)
      _ = 2 := by norm_num
  -- the parities
  have hA : DE8 wA := parity_A r (s 0) (hs1 0)
  have hB : DE8 wB := parity_B r s hs1
  by_cases hfin : ∑ k, (x k - (wA k : ℝ) / 2) ^ 2 ≤ 3 / 2
  · exact ⟨wA, hA, hfin⟩
  · exact ⟨wB, hB, by linarith⟩

/-! ### Every vector of `2E₈` is the doubled form of a lattice vector -/

theorem toSRE_add (v w : Fin 8 → ℤ) : toSRE (v + w) = toSRE v + toSRE w := by
  funext k; simp only [toSRE, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem toSRE_zsmul (n : ℤ) (v : Fin 8 → ℤ) : toSRE (n • v) = n • toSRE v := by
  funext k; simp only [toSRE, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- `toSRE` as an additive map. -/
def toSREHom : (Fin 8 → ℤ) →+ (Fin 8 → ℤ) where
  toFun := toSRE
  map_zero' := by funext k; simp [toSRE]
  map_add' := toSRE_add

theorem root_mem_range {u : Fin 8 → ℤ} (hu : u ∈ d8Roots ++ halfRoots) : u ∈ toSREHom.range := by
  obtain ⟨v, -, hv⟩ := List.mem_map.1 (sre_roots_perm.mem_iff.2 hu)
  exact ⟨v, hv⟩

/-- `2(e_i + e_7)`, `2(e_6 − e_7)` and `(1, …, 1)`. -/
def eSum (i : Fin 8) : Fin 8 → ℤ := fun k => (if k = i then 2 else 0) + (if k = 7 then 2 else 0)
def eDiff : Fin 8 → ℤ := fun k => (if k = 6 then 2 else 0) - (if k = 7 then 2 else 0)
def eOnes : Fin 8 → ℤ := fun _ => 1

theorem eSum_mem : ∀ i : Fin 8, i ≠ 7 → eSum i ∈ toSREHom.range := by
  intro i hi
  apply root_mem_range
  fin_cases i <;> first | (exact absurd rfl hi) | decide

theorem eDiff_mem : eDiff ∈ toSREHom.range := root_mem_range (by decide)

theorem eOnes_mem : eOnes ∈ toSREHom.range := root_mem_range (by decide)

theorem even_mem {w : Fin 8 → ℤ} (he : ∀ k, 2 ∣ w k) (h4 : 4 ∣ ∑ k, w k) : w ∈ toSREHom.range := by
  choose s hs using he
  have hsum : 2 ∣ s 7 - (s 0 + s 1 + s 2 + s 3 + s 4 + s 5 + s 6) := by
    simp only [Fin.sum_univ_eight, hs] at h4; omega
  obtain ⟨c, hc⟩ := hsum
  have hw : w = s 0 • eSum 0 + s 1 • eSum 1 + s 2 • eSum 2 + s 3 • eSum 3 + s 4 • eSum 4 + s 5 • eSum 5 + s 6 • eSum 6 +
      c • (eSum 6 - eDiff) := by
    funext k
    fin_cases k <;> simp [eSum, eDiff, hs] <;> omega
  rw [hw]
  have m := fun i hi => eSum_mem i hi
  refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  all_goals first
    | exact zsmul_mem (m _ (by decide)) _
    | exact zsmul_mem (sub_mem (m _ (by decide)) eDiff_mem) _

/-- **Every vector of `2E₈` is `toSRE v` of a lattice vector.** -/
theorem DE8_range {w : Fin 8 → ℤ} (h : DE8 w) : ∃ v, toSRE v = w := by
  obtain ⟨hpar, h4⟩ := h
  rcases hpar with he | ho
  · exact even_mem he h4
  · have hm : w - eOnes ∈ toSREHom.range := by
      apply even_mem
      · intro k; have := ho k; simp only [Pi.sub_apply, eOnes]; omega
      · simp only [Fin.sum_univ_eight, Pi.sub_apply, eOnes] at h4 ⊢; omega
    have := add_mem hm eOnes_mem
    rwa [sub_add_cancel] at this

end RH.IcosianPrimes
