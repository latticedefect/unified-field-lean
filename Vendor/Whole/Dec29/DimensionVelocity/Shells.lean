import Vendor.Whole.Dec29.DimensionVelocity.Rungs
import Vendor.Whole.Dec24.PackingJoins.DesignsGegenbauer
import Vendor.Whole.Dec27.ColourTime.ColourTime
import Vendor.Whole.Nov11.FourD
import Vendor.Nov01.E8Fold

/-!
# The velocity of the dimensions on the roots of `E₈`, on the 24 Hurwitz units, and in the two folds of `E₈`

`Spread.lean` and `Rungs.lean` hold for vectors with the second and fourth moments of the sphere. Here are the tree's, each by name.

* **`e8_round4`**: the 240 roots of `E₈`, from `RH.PackingJoins.e8_isDesign_seven` (`Round4.of_isDesign` for any design of strength 4).
* **`hurwitz_round4`**: the 24 Hurwitz units, `D₄` at length 1, from `RH.FourD.hurwitz_moment_two`, `hurwitz_moment_four`.
* `hexagon_round4`: the six vectors of the hexagon, for the first row, `D = 2`.
* `cubic_velocity`: the eight vectors `±eᵢ` of `ℤ⁴` are not such: on the plane of the first two axes every one of them has velocity `±1`, mean
  square `1` and not `1/3`.

**What follows on `E₈`.**
* **`e8_mean_spread`**: under every orthogonal projection of `ℝ⁸`, onto any subspace, the 240 velocities have mean `v = (A − B)/(A + B)` and variance
  `(1 − v²)/5`.
* **`e8_half`**: when half is kept, the mean is `0`, the root mean square is `1/√5`, and its rapidity is `log φ`, whatever the projection.
* **`colour_time`**: the projection onto the six signed colours of `RH.ColourTime` hides the two signed times: the mean velocity is `½`, the velocity of three
  dimensions against one. Doubling every direction by its sign does not change it.
* **`golden_velocity`**: in the golden fold (`RH.Connect.E8Fold.proj`) every root has velocity exactly `1/√5` or `−1/√5`, so its Doppler factor is `φ²` or
  `φ⁻²` (`golden_doppler`). From `two_shells`: `120` roots each (`roots_G_count_zero`, `roots_G_count_neg_two`).
* **`triality_velocity`**, `triality_counts`: in the triality projection (`RH.ColourTime.avg`) the velocities are `1`, `−1` (12 roots each) and `⅓`, `−⅓` (108
  each). The kept and hidden shares of those 216 are `⅔` and `⅓`, the pair of the rung `q = 2` (`RH.BoostRotation.tanh_rapidity_two`).
  Two folds with the same mean and the same mean square: one puts every root at the typical velocity, the other none.

**Test for triviality.** `e8_mean_spread` is `spread` on a design the tree has proved. `golden_velocity` is `two_shells` read as a relative difference: the join
is that its `1/√5` is `√(2/(8 + 2))`, the typical velocity of every half projection in dimension 8. The two folds and the colour frame were defined before
and for other reasons.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DimensionVelocity

open Finset Matrix YangMills.SurfaceGravity RH.BoostRotation RH.GluedGenus RH.PackingJoins
open scoped goldenRatio

/-! ## 1. The vectors -/

/-- A design of strength 4, in the tree's moment form, has the second and fourth moments of the sphere for every real matrix. -/
theorem Round4.of_isDesign {n : ℕ} {ρ : ℚ} {X : Finset (Fin n → ℚ)} (hX : ∀ x ∈ X, x ⬝ᵥ x = ρ) (hd : IsDesign 4 ρ X) :
    Round4 X (fun y a => ((y a : ℚ) : ℝ)) ρ := by
  refine Round4.of_rat (y := fun y => y) hX (fun u => ?_) (fun u => ?_)
  · have := hd 2 (by norm_num) u
    simp only [sphereMoment, Nat.mod_self, if_true, Nat.div_self two_pos, prod_range_one, Nat.cast_zero, mul_zero, zero_add, add_zero, pow_one] at this
    rw [this]
    ring
  · have := hd 4 le_rfl u
    simp only [sphereMoment, show 4 % 2 = 0 from rfl, if_true, show 4 / 2 = 2 from rfl, prod_range_succ, prod_range_zero] at this
    rw [this]
    push_cast
    field_simp
    ring

/-- **The 240 roots of `E₈`.** -/
theorem e8_round4 : Round4 e8Roots (fun y a => ((y a : ℚ) : ℝ)) 2 := by
  have := Round4.of_isDesign e8Roots_dot_self fun k hk u => e8_isDesign_seven k (by omega) u
  exact_mod_cast this

theorem e8_nonempty : e8Roots.Nonempty := by rw [← card_pos, e8Roots_card_vendored]; norm_num

/-- A vector of the 24-vector star as a function. -/
def tup (v : ℚ × ℚ × ℚ × ℚ) : Fin 4 → ℚ := ![v.1, v.2.1, v.2.2.1, v.2.2.2]

theorem tup_dot (v : ℚ × ℚ × ℚ × ℚ) (u : Fin 4 → ℚ) : tup v ⬝ᵥ u = RH.FourD.dot4 v (u 0, u 1, u 2, u 3) := by
  simp [tup, dotProduct, Fin.sum_univ_four, RH.FourD.dot4]

theorem hurwitzStar_nodup : RH.FourD.hurwitzStar.Nodup := by decide +kernel

theorem hurwitzStar_card : RH.FourD.hurwitzStar.toFinset.card = 24 := by
  rw [List.toFinset_card_of_nodup hurwitzStar_nodup, RH.FourD.hurwitzStar_length]

/-- **The 24 Hurwitz units.** -/
theorem hurwitz_round4 : Round4 RH.FourD.hurwitzStar.toFinset (fun v a => ((tup v a : ℚ) : ℝ)) 1 := by
  have hq : ∀ u : Fin 4 → ℚ, RH.FourD.nsq4 (u 0, u 1, u 2, u 3) = u ⬝ᵥ u := fun u => by
    simp [RH.FourD.nsq4, RH.FourD.dot4, dotProduct, Fin.sum_univ_four]
  have h := Round4.of_rat (S := RH.FourD.hurwitzStar.toFinset) (y := tup) (ρ := 1) (fun v hv => ?_) (fun u => ?_) (fun u => ?_)
  · exact_mod_cast h
  · have := RH.FourD.hurwitzStar_unit v (List.mem_toFinset.1 hv)
    rw [tup_dot]
    exact this
  · simp only [tup_dot]
    rw [List.sum_toFinset _ hurwitzStar_nodup, hurwitzStar_card, ← hq]
    have := RH.FourD.hurwitz_moment_two (u 0, u 1, u 2, u 3)
    unfold RH.FourD.moment at this
    rw [this]
    norm_num
  · simp only [tup_dot]
    rw [List.sum_toFinset _ hurwitzStar_nodup, hurwitzStar_card, ← hq]
    have := RH.FourD.hurwitz_moment_four (u 0, u 1, u 2, u 3)
    unfold RH.FourD.moment at this
    rw [this]
    norm_num

/-- The six vectors of the hexagon, of length² `4`. -/
def hexagon : Fin 6 → Fin 2 → ℝ := ![![2, 0], ![-2, 0], ![1, √3], ![-1, -√3], ![1, -√3], ![-1, √3]]

/-- **The hexagon.** -/
theorem hexagon_round4 : Round4 (univ : Finset (Fin 6)) hexagon 4 := by
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  refine ⟨fun i _ => ?_, fun a b => ?_, fun a b c d => ?_⟩
  · fin_cases i <;> simp [hexagon, dotProduct] <;> norm_num
  · fin_cases a <;> fin_cases b <;> simp [hexagon, Fin.sum_univ_six, one_apply] <;> norm_num
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [hexagon, Fin.sum_univ_six, one_apply] <;> norm_num

/-! ## 2. Every projection of `E₈` -/

/-- **The 240 velocities under any orthogonal projection of `ℝ⁸`**: the mean is the relative difference of the dimensions, the variance `(1 − v²)/5`. -/
theorem e8_mean_spread {P : Matrix (Fin 8) (Fin 8) ℝ} (hP : IsOrthProj P) :
    (∑ y ∈ e8Roots, vel P (fun a => ((y a : ℚ) : ℝ))) / 240 = velocity P.rank (1 - P).rank ∧
      (∑ y ∈ e8Roots, (vel P (fun a => ((y a : ℚ) : ℝ)) - velocity P.rank (1 - P).rank) ^ 2) / 240 =
        (1 - velocity P.rank (1 - P).rank ^ 2) / 5 := by
  have h1 := mean_velocity e8_round4 e8_nonempty two_pos hP
  have h2 := spread e8_round4 e8_nonempty two_pos hP
  rw [e8Roots_card_vendored] at h1 h2
  refine ⟨by exact_mod_cast h1, ?_⟩
  push_cast at h2
  rw [h2]
  ring

/-- **Half of `E₈`**: whatever the projection onto four dimensions, the mean velocity is `0`, the root mean square is `1/√5`, and its rapidity is `log φ`. -/
theorem e8_half {P : Matrix (Fin 8) (Fin 8) ℝ} (hP : IsOrthProj P) (h4 : P.rank = 4) :
    (∑ y ∈ e8Roots, vel P (fun a => ((y a : ℚ) : ℝ))) / 240 = 0 ∧
      √((∑ y ∈ e8Roots, vel P (fun a => ((y a : ℚ) : ℝ)) ^ 2) / 240) = 1 / √5 ∧
      rapidity (doppler √((∑ y ∈ e8Roots, vel P (fun a => ((y a : ℚ) : ℝ)) ^ 2) / 240)) = Real.log φ := by
  have hadd := hP.rank_add
  have hhalf : P.rank = (1 - P).rank := by
    rw [h4] at hadd ⊢
    have : ((1 - P).rank : ℝ) = 4 := by push_cast at hadd; linarith
    exact_mod_cast this.symm
  have h1 := mean_sq_half e8_round4 e8_nonempty two_pos hP hhalf
  rw [e8Roots_card_vendored] at h1
  have e : √((∑ y ∈ e8Roots, vel P (fun a => ((y a : ℚ) : ℝ)) ^ 2) / 240) = typ 8 := by
    have h2 := h1.2
    push_cast at h2
    rw [typ, h2]
  exact ⟨by exact_mod_cast h1.1, by rw [e, typ_eight], by rw [e, rapidity_eight]⟩

/-! ## 3. Three colours and time, each with a sign -/

/-- Eight times the projection onto the six signed colours. -/
def colourZ : Matrix (Fin 8) (Fin 8) ℤ := fun a b => ∑ σ, ∑ c, RH.ColourTime.colour σ c a * RH.ColourTime.colour σ c b

/-- The projection onto the six signed colours; it hides the two signed times. -/
def colourP : Matrix (Fin 8) (Fin 8) ℝ := (1 / 8 : ℝ) • (Int.castRingHom ℝ).mapMatrix colourZ

theorem colourZ_sq : colourZ * colourZ = 8 • colourZ := by decide +kernel
theorem colourZ_symm : colourZᵀ = colourZ := by decide +kernel
theorem colourZ_trace : colourZ.trace = 48 := by decide +kernel
/-- It keeps every colour. -/
theorem colourZ_colour : ∀ σ c, colourZ *ᵥ RH.ColourTime.colour σ c = 8 • RH.ColourTime.colour σ c := by decide +kernel
/-- It hides both times. -/
theorem colourZ_time : ∀ σ, colourZ *ᵥ RH.ColourTime.time σ = 0 := by decide +kernel

theorem colourP_proj : IsOrthProj colourP := by
  constructor
  · rw [colourP, smul_mul_smul_comm, ← map_mul, colourZ_sq, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  · rw [colourP, transpose_smul, RingHom.mapMatrix_apply, ← transpose_map, colourZ_symm]

theorem colourP_rank : colourP.rank = 6 ∧ (1 - colourP).rank = 2 := by
  have h : colourP.trace = 6 := by
    have := congrArg (Int.cast : ℤ → ℝ) colourZ_trace
    rw [colourP, trace_smul]
    have e : ((Int.castRingHom ℝ).mapMatrix colourZ).trace = ((colourZ.trace : ℤ) : ℝ) := by simp [trace]
    rw [e, this]
    norm_num
  have h1 : (colourP.rank : ℝ) = 6 := by rw [← colourP_proj.trace_eq, h]
  have h2 := colourP_proj.rank_add
  rw [h1] at h2
  have h3 : ((1 - colourP).rank : ℝ) = 2 := by push_cast at h2; linarith
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h3⟩

/-- **Three signed colours against signed time**: the mean velocity of the roots is `½`, that of three dimensions against one. -/
theorem colour_time : (∑ y ∈ e8Roots, vel colourP (fun a => ((y a : ℚ) : ℝ))) / 240 = 1 / 2 ∧ velocity 6 2 = 1 / 2 ∧ velocity 3 1 = 1 / 2 := by
  have h := (e8_mean_spread colourP_proj).1
  rw [colourP_rank.1, colourP_rank.2] at h
  refine ⟨?_, by norm_num [velocity], by norm_num [velocity]⟩
  rw [h]
  norm_num [velocity]

/-! ## 4. The golden fold -/

section Golden

open RH.Connect.E8Fold

/-- The kept and the hidden length² of a root in the golden fold. -/
theorem golden_shares {v : V} (hv : v ∈ roots) :
    Bf (proj (√5) (vR v)) (proj (√5) (vR v)) = 1 + (1 + (ip v (goldE8 *ᵥ v) : ℝ)) / √5 ∧
      Bf (proj (-√5) (vR v)) (proj (-√5) (vR v)) = 1 - (1 + (ip v (goldE8 *ᵥ v) : ℝ)) / √5 := by
  have h5 : √5 * √5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h0 : √5 ≠ 0 := by positivity
  have hn : (ip v v : ℝ) = 2 := by exact_mod_cast roots_norm_two_vendored v hv
  constructor
  · rw [Bf_proj_self_vendored _ h5, gR_vR_vendored, Bf_vR_vendored, Bf_vR_vendored, hn]
    field_simp
    linear_combination 10 * (1 + (ip v (goldE8 *ᵥ v) : ℝ)) * h5
  · rw [Bf_proj_self_vendored _ (by linarith : -√5 * -√5 = (5 : ℝ)), gR_vR_vendored, Bf_vR_vendored, Bf_vR_vendored, hn]
    field_simp
    linear_combination (-10) * (1 + (ip v (goldE8 *ᵥ v) : ℝ)) * h5

/-- **In the golden fold every root moves at exactly the typical velocity**, `1/√5` or `−1/√5`. -/
theorem golden_velocity {v : V} (hv : v ∈ roots) :
    velocity (Bf (proj (√5) (vR v)) (proj (√5) (vR v))) (Bf (proj (-√5) (vR v)) (proj (-√5) (vR v))) = typ 8 ∨
      velocity (Bf (proj (√5) (vR v)) (proj (√5) (vR v))) (Bf (proj (-√5) (vR v)) (proj (-√5) (vR v))) = -typ 8 := by
  obtain ⟨h1, h2⟩ := golden_shares hv
  rw [h1, h2, typ_eight, velocity]
  rcases roots_G_values_vendored v hv with h | h <;> rw [h]
  · left; push_cast; ring
  · right; push_cast; ring

/-- **Its Doppler factor is `φ²` or `φ⁻²`.** -/
theorem golden_doppler {v : V} (hv : v ∈ roots) :
    doppler (velocity (Bf (proj (√5) (vR v)) (proj (√5) (vR v))) (Bf (proj (-√5) (vR v)) (proj (-√5) (vR v)))) = φ ^ 2 ∨
      doppler (velocity (Bf (proj (√5) (vR v)) (proj (√5) (vR v))) (Bf (proj (-√5) (vR v)) (proj (-√5) (vR v)))) = (φ ^ 2)⁻¹ := by
  rcases golden_velocity hv with h | h <;> rw [h]
  · exact Or.inl doppler_eight
  · right
    rw [← doppler_eight, doppler, doppler, inv_div]
    congr 1
    ring

end Golden

/-! ## 5. The triality projection -/

section Triality

open RH.ColourTime RH.GrassmannCluster

/-- The kept and the hidden length² of a doubled root in the triality projection. -/
def triShares (y : Fin 8 → ℤ) : ℚ × ℚ :=
  (dotQ (avg fun i => (y i : ℚ)) (avg fun i => (y i : ℚ)),
    dotQ (fun i => (y i : ℚ) - avg (fun i => (y i : ℚ)) i) fun i => (y i : ℚ) - avg (fun i => (y i : ℚ)) i)

theorem triality_shares : ∀ y ∈ rootsDbl, triShares y = (8, 0) ∨ triShares y = (0, 8) ∨ triShares y = (16 / 3, 8 / 3) ∨ triShares y = (8 / 3, 16 / 3) := by
  decide +kernel

/-- **The counts**: 12 roots lie in the kept four dimensions, 12 in the hidden four, 108 keep two thirds and 108 keep one third. -/
theorem triality_counts :
    rootsDbl.countP (fun y => decide (triShares y = (8, 0))) = 12 ∧ rootsDbl.countP (fun y => decide (triShares y = (0, 8))) = 12 ∧
      rootsDbl.countP (fun y => decide (triShares y = (16 / 3, 8 / 3))) = 108 ∧
      rootsDbl.countP (fun y => decide (triShares y = (8 / 3, 16 / 3))) = 108 := by
  decide +kernel

/-- **In the triality projection the velocities are `±1` and `±⅓`**, `⅓` the velocity of the rung `q = 2`. -/
theorem triality_velocity {y : Fin 8 → ℤ} (hy : y ∈ rootsDbl) :
    (velocity (triShares y).1 (triShares y).2 = 1 ∨ velocity (triShares y).1 (triShares y).2 = -1 ∨
      velocity (triShares y).1 (triShares y).2 = 1 / 3 ∨ velocity (triShares y).1 (triShares y).2 = -(1 / 3)) ∧
      (1 / 3 : ℝ) = Real.tanh (rapidity 2) := by
  refine ⟨?_, tanh_rapidity_two.symm⟩
  rcases triality_shares y hy with h | h | h | h <;> rw [h] <;> norm_num [velocity]

end Triality

/-! ## 6. Vectors that are not round -/

/-- The projection onto the plane of the first two axes of `ℝ⁴`. -/
def planeP : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, 1, 0, 0]

/-- **On the plane of two axes the eight vectors `±eᵢ` all have velocity `±1`**: their mean square is `1`, not `2/(4 + 2)`. -/
theorem cubic_velocity : ∀ v ∈ RH.FourD.cubicStar, vel planeP (fun a => ((tup v a : ℚ) : ℝ)) ^ 2 = 1 := by
  simp only [RH.FourD.cubicStar, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [vel, velocity, planeP, tup, sub_mulVec, mulVec_diagonal, dotProduct, Fin.sum_univ_four]

end RH.DimensionVelocity
