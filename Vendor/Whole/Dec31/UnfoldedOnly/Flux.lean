import Vendor.Whole.Dec31.UnfoldedOnly.Compare
import Vendor.Whole.Dec30.EinsteinLimit.OnlyFlux

/-!
# The bonds of the current, for points in any copies of the table

Thirteenth file of the second half of Root II on the unfolded lattice. `Tj j z` is the derivative of the coupling along the motion of the point `j`, times the square of the cut-off, read with that point in the table; `flx = dens₀ ∑ h(θ_j) Tj j`.

* `f1`, `f2`: the parts of a bond that belong to its first and to its second point. `sum_Tj`: the sum over the points as a sum over the bonds.
* `bond_any`: one bond, for two points in any copies: if they are not in one copy and one of them is in the cut-off, they are at least `δ₀` apart. **`flux_bad`**: `|flx z| ≤ C (1 + dens₀ V(z))`, for all configurations.
* **`flux_good`**: if the points of the arc are, after one common relabelling, within `ρ` of the path, then `flx z` is `∫ h' ⟨k(w), w_θ⟩` up to `C (ρ + 1/(n + 1)) (1 + dens₀ V(z))`. Outside the arc the configuration is blended into the path.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.EinsteinLimit (cpl cpl_cz dens₀ motF fderiv_sqd_motion abs_fderiv_fst_le abs_fderiv_snd_le fderiv_sqd_weights fderiv_cpl_bonds bond_all CutF vf Path cur dθ flux_near sum_le_dens per_next test_lip im_tileC norm_sq_step_le coe_mem_tileC)
open RH.GravityLaw.RootIILimit (sqd test_bound)

open scoped Topology ENNReal NNReal ComplexConjugate Real ContDiff

variable {N : ℕ}

/-! ## 1. One bond -/

open Classical in
/-- The part of a bond that belongs to its first point, read with that point in the table. -/
def f1 (χ : ℂ → ℝ) (α β : ℝ) (z w : ℍ) : ℝ := if h : ∃ g : W, g • z ∈ tile then χ (Classical.choose h • z : ℍ) ^ 2 * fderiv ℝ sqd (((Classical.choose h • z : ℍ) : ℂ), ((Classical.choose h • w : ℍ) : ℂ)) (motF α β (Classical.choose h • z : ℍ), 0) else 0

open Classical in
/-- The part of a bond that belongs to its second point, read with that point in the table. -/
def f2 (χ : ℂ → ℝ) (α β : ℝ) (z w : ℍ) : ℝ := if h : ∃ g : W, g • w ∈ tile then χ (Classical.choose h • w : ℍ) ^ 2 * fderiv ℝ sqd (((Classical.choose h • z : ℍ) : ℂ), ((Classical.choose h • w : ℍ) : ℂ)) (0, motF α β (Classical.choose h • w : ℍ)) else 0

theorem copy_eq {g h : W} {z : ℍ} (hg : g • z ∈ tile) (hh : h • z ∈ tile) : h = g := WallCrossing.copy_unique hg (subset_closure hh)

theorem f1_of {χ : ℂ → ℝ} {α β : ℝ} {g : W} {z w : ℍ} (hg : g • z ∈ tile) : f1 χ α β z w = χ (g • z : ℍ) ^ 2 * fderiv ℝ sqd (((g • z : ℍ) : ℂ), ((g • w : ℍ) : ℂ)) (motF α β (g • z : ℍ), 0) := by
  have h : ∃ g : W, g • z ∈ tile := ⟨g, hg⟩
  have e := copy_eq hg (Classical.choose_spec h)
  rw [f1, dif_pos h, e]

theorem f2_of {χ : ℂ → ℝ} {α β : ℝ} {g : W} {z w : ℍ} (hg : g • w ∈ tile) : f2 χ α β z w = χ (g • w : ℍ) ^ 2 * fderiv ℝ sqd (((g • z : ℍ) : ℂ), ((g • w : ℍ) : ℂ)) (0, motF α β (g • w : ℍ)) := by
  have h : ∃ g : W, g • w ∈ tile := ⟨g, hg⟩
  have e := copy_eq hg (Classical.choose_spec h)
  rw [f2, dif_pos h, e]

/-- **One bond, for two points in any copies of the table.** -/
theorem bond_any {χ : ℂ → ℝ} {α β Λ B δ₀ H e p q : ℝ} (h0 : ∀ z, 0 ≤ χ z) (h1 : ∀ z, χ z ≤ 1) (hB : 0 ≤ B) (hΛ0 : 0 ≤ Λ) (hΛ : ∀ z w : ℍ, |χ z - χ w| ≤ Λ * dist z w)
    (hm : ∀ z : ℍ, χ z ≠ 0 → ‖motF α β z‖ / z.im ≤ B) (hδ : 0 < δ₀) (hfar : ∀ z w : ℍ, χ z ≠ 0 → w ∉ tile → δ₀ ≤ dist z w) (hp : |p| ≤ H) (hq : |q| ≤ H) (hpq : |p - q| ≤ e) (z w : ℍ) :
    |p * f1 χ α β z w + q * f2 χ α β z w| ≤ 2 * B * (e * dist z w + H * (2 * Λ + 2 / δ₀) * dist z w ^ 2) := by
  have hH : 0 ≤ H := (abs_nonneg _).trans hp
  have he : 0 ≤ e := (abs_nonneg _).trans hpq
  have hd : 0 ≤ dist z w := dist_nonneg
  have sq1 : ∀ x : ℂ, χ x ^ 2 ≤ 1 := fun x => pow_le_one₀ (h0 x) (h1 x)
  by_cases hc : ∃ g : W, g • z ∈ tile ∧ g • w ∈ tile
  · obtain ⟨g, hz, hw⟩ := hc
    rw [f1_of hz, f2_of hw]
    have e1 : p * (χ (g • z : ℍ) ^ 2 * fderiv ℝ sqd (((g • z : ℍ) : ℂ), ((g • w : ℍ) : ℂ)) (motF α β (g • z : ℍ), 0)) + q * (χ (g • w : ℍ) ^ 2 * fderiv ℝ sqd (((g • z : ℍ) : ℂ), ((g • w : ℍ) : ℂ)) (0, motF α β (g • w : ℍ))) =
        (p * χ (g • z : ℍ) ^ 2 - q * χ (g • w : ℍ) ^ 2) * fderiv ℝ sqd (((g • z : ℍ) : ℂ), ((g • w : ℍ) : ℂ)) (motF α β (g • z : ℍ), 0) := by
      have := fderiv_sqd_motion α β (RootIILimit.coe_mem_upp (g • z) (g • w))
      linear_combination q * χ (g • w : ℍ) ^ 2 * this
    have h2 := bond_all (χ := fun x => χ x ^ 2) (α := α) (β := β) (Λ := 2 * Λ) (B := B) (K₀ := H) (e := e) (p := p) (q := q) (fun x => sq_nonneg _) sq1 hB (fun x y => by
      have a := hΛ x y
      rw [show χ x ^ 2 - χ y ^ 2 = (χ x + χ y) * (χ x - χ y) by ring, abs_mul, abs_of_nonneg (add_nonneg (h0 _) (h0 _)), mul_assoc]
      exact mul_le_mul (by linarith [h1 x, h1 y]) a (abs_nonneg _) (by norm_num)) (fun x hx => hm x fun h => hx (by simp only [h]; norm_num)) hq hpq (g • z) (g • w)
    rw [e1]
    refine h2.trans ?_
    rw [dist_smul]
    have : 0 ≤ 2 * B * (H * (2 / δ₀) * dist z w ^ 2) := by positivity
    nlinarith
  · have g1 : |f1 χ α β z w| ≤ 2 * B * (1 / δ₀ * dist z w ^ 2) := by
      by_cases hz : ∃ g : W, g • z ∈ tile
      · obtain ⟨g, hz⟩ := hz
        rw [f1_of hz]
        by_cases hx : χ (g • z : ℍ) = 0
        · rw [hx]; simp; positivity
        · have d := hfar _ _ hx fun hw => hc ⟨g, hz, hw⟩
          rw [dist_smul] at d
          have a := (abs_fderiv_fst_le (g • z) (g • w) (motF α β (g • z : ℍ))).trans (mul_le_mul_of_nonneg_left (hm _ hx) (by positivity))
          rw [dist_smul] at a
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          have b := mul_le_mul (sq1 (g • z : ℍ)) a (abs_nonneg _) zero_le_one
          refine b.trans ?_
          have c : dist z w ≤ 1 / δ₀ * dist z w ^ 2 := by rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hδ]; nlinarith
          nlinarith
      · rw [f1, dif_neg hz, abs_zero]; positivity
    have g2 : |f2 χ α β z w| ≤ 2 * B * (1 / δ₀ * dist z w ^ 2) := by
      by_cases hw : ∃ g : W, g • w ∈ tile
      · obtain ⟨g, hw⟩ := hw
        rw [f2_of hw]
        by_cases hx : χ (g • w : ℍ) = 0
        · rw [hx]; simp; positivity
        · have d := hfar _ _ hx fun hz => hc ⟨g, hz, hw⟩
          rw [dist_smul, dist_comm] at d
          have a := (abs_fderiv_snd_le (g • z) (g • w) (motF α β (g • w : ℍ))).trans (mul_le_mul_of_nonneg_left (hm _ hx) (by positivity))
          rw [dist_smul] at a
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          have b := mul_le_mul (sq1 (g • w : ℍ)) a (abs_nonneg _) zero_le_one
          refine b.trans ?_
          have c : dist z w ≤ 1 / δ₀ * dist z w ^ 2 := by rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hδ]; nlinarith
          nlinarith
      · rw [f2, dif_neg hw, abs_zero]; positivity
    obtain ⟨x, hx⟩ : ∃ x, x = 2 * B * (1 / δ₀ * dist z w ^ 2) := ⟨_, rfl⟩
    rw [← hx] at g1 g2
    have x0 : 0 ≤ x := (abs_nonneg _).trans g1
    calc _ ≤ |p| * |f1 χ α β z w| + |q| * |f2 χ α β z w| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ H * x + H * x := add_le_add (mul_le_mul hp g1 (abs_nonneg _) hH) (mul_le_mul hq g2 (abs_nonneg _) hH)
      _ ≤ _ := by
        have t1 : H * x + H * x = 2 * B * (H * (2 / δ₀) * dist z w ^ 2) := by rw [hx]; ring
        have t2 : 0 ≤ 2 * B * (e * dist z w + H * (2 * Λ) * dist z w ^ 2) := by positivity
        rw [t1]; nlinarith

/-! ## 2. The sum over the points -/

section sum

variable {χ χ₂ : ℂ → ℝ} {K K₂ : Set ℍ} {α β s₀ C : ℝ} (hc : Cut χ χ₂ K K₂ α β s₀ C)

/-- The derivative of the coupling along the motion of the point `j`, times the square of the cut-off, read with the point `j` in the table. -/
def Tj (χ χ₂ : ℂ → ℝ) (α β : ℝ) (j : Fin (N + 1)) (z : Cf N) : ℝ := tg j (siteU χ j) z ^ 2 * tg j (dcp χ₂ α β j) z

include hc

theorem Tj_of {j : Fin (N + 1)} {g : W} {z : Cf N} (hg : g • z ∈ gset j) : Tj χ χ₂ α β j z = χ ((g • z) j) ^ 2 * fderiv ℝ cpl (cz (g • z)) (Pi.single j (motF α β ((g • z) j))) := by
  rw [Tj, tg_of_mem hg, tg_of_mem hg, dcp]
  show χ ((g • z) j) ^ 2 * (χ₂ ((g • z) j) * _) = _
  by_cases hz : (g • z) j ∈ K
  · rw [hc.eq_one _ hz, one_mul]; rfl
  · rw [hc.one.off _ hz]; ring

/-- The derivative along one point, by the two bonds of that point. -/
theorem Tj_bonds (j : Fin (N + 1)) (z : Cf N) : Tj χ χ₂ α β j z = f1 χ α β (z j) (z (finRotate (N + 1) j)) + f2 χ α β (z ((finRotate (N + 1)).symm j)) (z j) := by
  by_cases h : ∃ g : W, g • z ∈ gset j
  · obtain ⟨g, hg⟩ := h
    have hg' : g • z j ∈ tile := hg
    rw [Tj_of hc hg, f1_of hg', f2_of hg', fderiv_cpl_bonds, ← mul_add]
    congr 1
    have e : ∀ l, fderiv ℝ sqd (((g • z) l : ℂ), ((g • z) (finRotate (N + 1) l) : ℂ)) ((Pi.single j (motF α β ((g • z) j)) : Fin (N + 1) → ℂ) l, (Pi.single j (motF α β ((g • z) j)) : Fin (N + 1) → ℂ) (finRotate (N + 1) l)) =
        (if l = j then fderiv ℝ sqd (((g • z) j : ℂ), ((g • z) (finRotate (N + 1) j) : ℂ)) (motF α β ((g • z) j), 0) else 0) +
          (if l = (finRotate (N + 1)).symm j then fderiv ℝ sqd (((g • z) ((finRotate (N + 1)).symm j) : ℂ), ((g • z) j : ℂ)) (0, motF α β ((g • z) j)) else 0) := fun l => by
      have s : (((Pi.single j (motF α β ((g • z) j)) : Fin (N + 1) → ℂ) l, (Pi.single j (motF α β ((g • z) j)) : Fin (N + 1) → ℂ) (finRotate (N + 1) l)) : ℂ × ℂ) =
          ((Pi.single j (motF α β ((g • z) j)) : Fin (N + 1) → ℂ) l, 0) + (0, (Pi.single j (motF α β ((g • z) j)) : Fin (N + 1) → ℂ) (finRotate (N + 1) l)) := by simp
      rw [s, map_add]
      congr 1
      · by_cases hl : l = j
        · subst hl; simp
        · rw [if_neg hl, Pi.single_eq_of_ne hl]; exact map_zero _
      · by_cases hl : l = (finRotate (N + 1)).symm j
        · have hl' : finRotate (N + 1) l = j := by rw [hl, Equiv.apply_symm_apply]
          rw [if_pos hl, hl', ← hl]; simp
        · have hl' : finRotate (N + 1) l ≠ j := fun h => hl (by rw [← h, Equiv.symm_apply_apply])
          rw [if_neg hl, Pi.single_eq_of_ne hl']; exact map_zero _
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j, Finset.sum_ite_eq' Finset.univ ((finRotate (N + 1)).symm j)]
    simp only [Finset.mem_univ, if_true]
    rfl
  · have h' : ¬∃ g : W, g • z j ∈ tile := h
    rw [Tj, tg_of_not h, f1, f2, dif_neg h', dif_neg h']; ring

/-- **The sum over the points as a sum over the bonds.** -/
theorem sum_Tj (a : Fin (N + 1) → ℝ) (z : Cf N) : ∑ j, a j * Tj χ χ₂ α β j z = ∑ l, (a l * f1 χ α β (z l) (z (finRotate (N + 1) l)) + a (finRotate (N + 1) l) * f2 χ α β (z l) (z (finRotate (N + 1) l))) := by
  simp only [Tj_bonds hc, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [← Equiv.sum_comp (finRotate (N + 1)) fun j => a j * f2 χ α β (z ((finRotate (N + 1)).symm j)) (z j)]
  simp only [Equiv.symm_apply_apply]

end sum

/-- The bonds of the current, in the units of the classical lattice. -/
def flx (L : ℝ) (n : ℕ) (χ χ₂ : ℂ → ℝ) (α β : ℝ) (h : Test L) (z : Cf n) : ℝ := dens₀ L n * ∑ j : Fin (n + 1), h.1 (j * (L / ((n : ℝ) + 1))) * Tj χ χ₂ α β j z

/-- **The bonds are bounded by the coupling, for all configurations.** -/
theorem flux_bad {L : ℝ} (hL : 0 < L) {χ χ₂ : ℂ → ℝ} {K K₂ : Set ℍ} {α β s₀ C₀ : ℝ} (hc : Cut χ χ₂ K K₂ α β s₀ C₀) {U : Set ℂ} (hχ : CutF χ U) (h : Test L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (z : Cf n), |flx L n χ χ₂ α β h z| ≤ C * (1 + dens₀ L n * coupling z) := by
  obtain ⟨Λ, B, hΛ0, hB0, hΛ, hB⟩ := hχ.exists_lip α β
  obtain ⟨K₀, k0, hK₀⟩ := test_bound hL h
  obtain ⟨K₁, k1, hK₁⟩ := test_bound hL (Test.D h)
  obtain ⟨δ₀, hδ, hfar⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ z w : ℍ, χ z ≠ 0 → w ∉ tile → δ₀ ≤ dist z w := by
    obtain ⟨δ, hδ, h1⟩ := hc.one.cpt.exists_thickening_subset_open isOpen_tile hc.one.sub
    refine ⟨δ, hδ, fun z w hz hw => ?_⟩
    by_contra hlt
    refine hw (h1 (Metric.mem_thickening_iff.2 ⟨z, ?_, ?_⟩))
    · by_contra hz'; exact hz (hc.one.off z hz')
    · rw [dist_comm]; exact not_le.1 hlt
  refine ⟨2 * B * (K₁ / 2 * (L / 2 + 1) + K₀ * (2 * Λ + 2 / δ₀)), by positivity, fun n z => ?_⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd := (dens_pos hL n).le
  obtain ⟨a, ha⟩ : ∃ a, a = L / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hda : dens₀ L n * a = 1 / 2 := by rw [ha, dens₀]; field_simp
  rw [flx, sum_Tj hc, ← ha]
  have b1 : ∀ l : Fin (n + 1), |h.1 ((l : ℕ) * a) * f1 χ α β (z l) (z (finRotate (n + 1) l)) + h.1 ((finRotate (n + 1) l : ℕ) * a) * f2 χ α β (z l) (z (finRotate (n + 1) l))| ≤
      2 * B * (K₁ * a * ManyPoints.gap l z + K₀ * (2 * Λ + 2 / δ₀) * ManyPoints.gap l z ^ 2) := fun l => by
    refine bond_any hχ.nonneg hχ.le_one hB0 hΛ0 hΛ hB hδ hfar (hK₀ _) (hK₀ _) ?_ (z l) (z (finRotate (n + 1) l))
    rw [abs_sub_comm, show h.1 ((finRotate (n + 1) l : ℕ) * a) = h.1 ((l : ℕ) * a + a) by rw [ha]; exact per_next h.2.2 l]
    exact (test_lip h hK₁ _ _).trans (le_of_eq (by rw [add_sub_cancel_left, abs_of_pos ha0]))
  rw [abs_mul, abs_of_nonneg hd]
  have b2 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => b1 l)
  have b3 : ∑ l : Fin (n + 1), 2 * B * (K₁ * a * ManyPoints.gap l z + K₀ * (2 * Λ + 2 / δ₀) * ManyPoints.gap l z ^ 2) = 2 * B * (K₁ * a * ∑ l, ManyPoints.gap l z + K₀ * (2 * Λ + 2 / δ₀) * ∑ l, ManyPoints.gap l z ^ 2) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [b3] at b2
  have s1 : ∑ l, ManyPoints.gap l z ≤ L / 2 + dens₀ L n * coupling z := sum_le_dens hL n fun l => ManyPoints.gap l z
  have hv0 : 0 ≤ dens₀ L n * coupling z := mul_nonneg hd (coupling_nn z)
  refine (mul_le_mul_of_nonneg_left b2 hd).trans ?_
  rw [show ∑ l, ManyPoints.gap l z ^ 2 = coupling z from rfl]
  obtain ⟨v, hv⟩ : ∃ v, v = dens₀ L n * coupling z := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * Λ + 2 / δ₀ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  rw [← hv] at s1 hv0 ⊢
  rw [← hm]
  calc _ = 2 * B * (K₁ * (dens₀ L n * a) * ∑ l, ManyPoints.gap l z + K₀ * m * (dens₀ L n * coupling z)) := by ring
    _ = 2 * B * (K₁ / 2 * ∑ l, ManyPoints.gap l z + K₀ * m * v) := by rw [hda, ← hv]; ring
    _ ≤ 2 * B * (K₁ / 2 * (L / 2 + v) + K₀ * m * v) := by gcongr
    _ ≤ _ := by
      have : 0 ≤ 2 * B * (K₁ / 2 * (L / 2 + 1) + K₀ * m) * (1 + v) - 2 * B * (K₁ / 2 * (L / 2 + v) + K₀ * m * v) := by ring_nf; positivity
      linarith

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.sum_Tj
#print axioms RH.GravityLaw.UnfoldedOnly.flux_bad
