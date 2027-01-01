import Vendor.Whole.Jan01.OnTheWall.Weak

/-!
# Points on one wall, and points on several

Fourteenth file on universes that lie on a wall.

* `fix_two`: a relabelling of sign `1` that fixes two points is `1`. `one_swap`: a point near `z₀`, not `z₀`, that lies on a wall lies on one wall only.
* `near_stab`: near `z₀` only the relabellings that fix `z₀` return.
* **`exists_wl`**: a point on one wall can be relabelled to lie on `Re = 0` or `Re = 1/2`, in a region `Wl`. The arc `|z| = 1` goes to `Re = 1/2` by `z ↦ 1/(1 − z)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.OnTheWall

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedOnly
open RH.GravityLaw.HoleTable (noCopy)
open RH.GravityLaw.WallCrossing (noCopy_iff_swap closure_tile)

open scoped Topology ComplexConjugate MatrixGroups

theorem W_ext {g h : W} (e : ∀ z : ℍ, g • z = h • z) : g = h := Subtype.ext (Equiv.ext fun z => by rw [← W_smul, ← W_smul]; exact e z)

theorem SL_apply (s : SL(2, ℤ)) (z : ℍ) : ((s • z : ℍ) : ℂ) = (((s 0 0 : ℤ) : ℝ) * z + ((s 0 1 : ℤ) : ℝ)) / (((s 1 0 : ℤ) : ℝ) * z + ((s 1 1 : ℤ) : ℝ)) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp

/-- **A relabelling of sign `1` that fixes two points is `1`.** -/
theorem fix_two {g : W} (hg : chi g = 1) {z v : ℍ} (hzv : z ≠ v) (fz : g • z = z) (fv : g • v = v) : g = 1 := by
  obtain ⟨s, h | h⟩ := W_cases g
  swap
  · rw [h.1] at hg; norm_num at hg
  obtain ⟨a, b, c, d, ha, hb, hc, hd⟩ : ∃ a b c d : ℤ, a = s 0 0 ∧ b = s 0 1 ∧ c = s 1 0 ∧ d = s 1 1 := ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
  have hdet : a * d - b * c = 1 := by
    have := s.2
    rw [Matrix.det_fin_two] at this
    rw [ha, hb, hc, hd]; exact this
  have key : ∀ x : ℍ, g • x = x → (a : ℝ) - d = 2 * c * x.re ∧ (b : ℝ) = -(c * (x.re ^ 2 + x.im ^ 2)) := fun x hx => by
    have h1 := SL_apply s x
    rw [← h.2, hx, ← ha, ← hb, ← hc, ← hd] at h1
    have hden : ((c : ℝ) : ℂ) * x + ((d : ℝ) : ℂ) ≠ 0 := EinsteinLimit.moebius_ne (α := a) (β := b) (by exact_mod_cast hdet) x.im_pos
    rw [eq_div_iff hden] at h1
    have e1 := congrArg Complex.re h1
    have e2 := congrArg Complex.im h1
    have r : (x : ℂ).re = x.re := rfl
    have i : (x : ℂ).im = x.im := rfl
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, r, i] at e1 e2
    have hy := x.im_pos
    have e3 : (a : ℝ) - d = 2 * c * x.re := mul_right_cancel₀ hy.ne' (by linarith)
    exact ⟨e3, by linear_combination -e1 - x.re * e3⟩
  obtain ⟨k1, k2⟩ := key z fz
  obtain ⟨k3, k4⟩ := key v fv
  have hc0 : (c : ℝ) = 0 := by
    by_contra hne
    have r1 : z.re = v.re := by have := k1.symm.trans k3; exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hne) this
    have r2 : z.im ^ 2 = v.im ^ 2 := by
      have := neg_injective (k2.symm.trans k4)
      have := mul_left_cancel₀ hne this
      rw [r1] at this; linarith
    have r3 : z.im = v.im := (pow_left_inj₀ z.im_pos.le v.im_pos.le two_ne_zero).1 r2
    exact hzv (UpperHalfPlane.ext (Complex.ext r1 r3))
  rw [hc0] at k1 k2
  have hb0 : (b : ℝ) = 0 := by linarith
  have had : (a : ℝ) = d := by linarith
  have ha2 : (a : ℝ) ≠ 0 := fun e => by
    have h2 : (a : ℝ) * d - b * c = 1 := by exact_mod_cast hdet
    rw [e, hb0] at h2; norm_num at h2
  refine W_ext fun x => ?_
  rw [one_smul]
  refine UpperHalfPlane.ext ?_
  rw [h.2, SL_apply, ← ha, ← hb, ← hc, ← hd, hc0, hb0, ← had]
  have : ((a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha2
  simp only [Complex.ofReal_zero, zero_mul, zero_add, add_zero]
  field_simp

/-- **A point that is fixed by a swap, where all that fixes it fixes another point too, lies on one wall only.** -/
theorem one_swap {z v : ℍ} (hzv : z ≠ v) {g : W} (hg : chi g = -1) (fv : g • v = v) (hst : ∀ h : W, h • v = v → h • z = z) : ∀ h : W, h • v = v → h = 1 ∨ h = g := by
  have c2 : ∀ h : W, chi h = 1 ∨ chi h = -1 := fun h => by obtain ⟨s, k | k⟩ := W_cases h <;> simp [k.1]
  have two : ∀ h : W, chi h = -1 → h • v = v → g * h = 1 := fun h h1 h2 => by
    have f : (g * h) • v = v := by rw [mul_smul, h2, fv]
    exact fix_two (by rw [chi_mul, hg, h1]; norm_num) hzv (hst _ f) f
  intro h hv
  rcases c2 h with h1 | h1
  · exact Or.inl (fix_two h1 hzv (hst h hv) hv)
  · exact Or.inr (mul_left_cancel ((two h h1 hv).trans (two g hg fv).symm))

/-- **Near a point only what fixes it returns.** -/
theorem near_stab (z₀ : ℍ) : ∃ r : ℝ, 0 < r ∧ ∀ (g : W) (z : ℍ), dist z z₀ < r → dist (g • z) z₀ < r → g • z₀ = z₀ := by
  have hB : IsCompact (Metric.closedBall z₀ 1) := isCompact_closedBall _ _
  have hfin := finite_meet hB hB
  have h1 : ∀ g : W, ∃ r : ℝ, 0 < r ∧ (g • z₀ ≠ z₀ → 2 * r ≤ dist (g • z₀) z₀) := fun g => by
    by_cases h : g • z₀ = z₀
    · exact ⟨1, one_pos, fun h' => absurd h h'⟩
    · exact ⟨dist (g • z₀) z₀ / 2, by have := dist_pos.2 h; positivity, fun _ => by linarith⟩
  choose r hr hr' using h1
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℝ, 0 < m ∧ ∀ g ∈ hfin.toFinset, m ≤ r g := by
    by_cases hne : hfin.toFinset.Nonempty
    · obtain ⟨g, hg, hmin⟩ := hfin.toFinset.exists_min_image r hne
      exact ⟨r g, hr g, hmin⟩
    · exact ⟨1, one_pos, fun g hg => absurd ⟨g, hg⟩ hne⟩
  refine ⟨min m 1, by positivity, fun g z hz hgz => ?_⟩
  by_contra h
  have hg : g ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨z, Metric.mem_closedBall.2 (hz.le.trans (min_le_right _ _)), Metric.mem_closedBall.2 (hgz.le.trans (min_le_right _ _))⟩
  have h2 := hr' g h
  have h3 := hm' g hg
  have h4 := dist_triangle (g • z₀) (g • z) z₀
  rw [dist_smul, dist_comm z₀ z] at h4
  linarith [hz.trans_le (min_le_left m 1), hgz.trans_le (min_le_left m 1)]

theorem exists_SL {a b c d : ℤ} (h : a * d - b * c = 1) : ∃ s : SL(2, ℤ), s 0 0 = a ∧ s 0 1 = b ∧ s 1 0 = c ∧ s 1 1 = d :=
  ⟨⟨!![a, b; c, d], (Matrix.det_fin_two_of a b c d).trans h⟩, rfl, rfl, rfl, rfl⟩

/-- The two reflections: `z ↦ −z̄` and `z ↦ 1 − z̄`. -/
theorem exists_refl : (∃ g : W, chi g = -1 ∧ ∀ z : ℍ, ((g • z : ℍ) : ℂ) = 2 * ((0 : ℝ) : ℂ) - conj (z : ℂ)) ∧ ∃ g : W, chi g = -1 ∧ ∀ z : ℍ, ((g • z : ℍ) : ℂ) = 2 * ((1 / 2 : ℝ) : ℂ) - conj (z : ℂ) := by
  obtain ⟨g, h1, h2⟩ := exists_W_J
  refine ⟨⟨g, h1, fun z => by rw [h2, UpperHalfPlane.coe_J_smul]; simp⟩, ?_⟩
  obtain ⟨s, s1, s2, s3, s4⟩ := exists_SL (a := 1) (b := 1) (c := 0) (d := 1) (by norm_num)
  obtain ⟨k, h3, h4⟩ := exists_W_SL s
  refine ⟨k * g, by rw [chi_mul, h1, h3]; norm_num, fun z => ?_⟩
  rw [mul_smul, h4, SL_apply, s1, s2, s3, s4, h2, UpperHalfPlane.coe_J_smul]
  simp; ring

/-- The relabelling `z ↦ 1/(1 − z)` carries the arc `|z| = 1` to the line `Re = 1/2`. -/
theorem exists_turn : ∃ g : W, ∀ z : ℍ, Complex.normSq z = 1 → (g • z).re = 1 / 2 := by
  obtain ⟨s, s1, s2, s3, s4⟩ := exists_SL (a := 0) (b := 1) (c := -1) (d := 1) (by norm_num)
  obtain ⟨g, -, h⟩ := exists_W_SL s
  refine ⟨g, fun z hz => ?_⟩
  have e : ((g • z : ℍ) : ℂ) = 1 / (1 - z) := by rw [h, SL_apply, s1, s2, s3, s4]; push_cast; ring
  have h1 : ((g • z : ℍ) : ℂ).re = (g • z).re := rfl
  rw [← h1, e, one_div, Complex.inv_re]
  have hy := z.im_pos
  rw [Complex.normSq_apply] at hz
  have r : (z : ℂ).re = z.re := rfl
  have i : (z : ℂ).im = z.im := rfl
  rw [r, i] at hz
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, r, i]
  have h2 : z.re < 1 := by nlinarith
  have h3 : (1 - z.re) * (1 - z.re) + (0 - z.im) * (0 - z.im) = 2 * (1 - z.re) := by nlinarith
  have h4 : (1 - z.re) ≠ 0 := by linarith
  rw [h3]; field_simp

/-- **A point on one wall, relabelled to a line.** -/
theorem exists_wl {z₀ : ℍ} {g₀ : W} (hg₀ : chi g₀ = -1) (f₀ : g₀ • z₀ = z₀) (hst : ∀ h : W, h • z₀ = z₀ → h = 1 ∨ h = g₀) :
    ∃ (c : ℝ) (σ : W) (D : Set ℍ) (g : W), Wl c σ D ∧ g • z₀ ∈ D ∧ σ = g * g₀ * g⁻¹ := by
  -- on one of the two lines
  obtain ⟨g, c, σ, hσ, hre⟩ : ∃ (g : W) (c : ℝ) (σ : W), (chi σ = -1 ∧ ∀ z : ℍ, ((σ • z : ℍ) : ℂ) = 2 * c - conj (z : ℂ)) ∧ (g • z₀).re = c := by
    obtain ⟨⟨s₁, a1, a2⟩, ⟨s₂, b1, b2⟩⟩ := exists_refl
    obtain ⟨g, hg⟩ : ∃ g : W, g • z₀ ∈ closure tile := (exists_gauge (M := 1) 0 fun _ => z₀).1
    have hn : g • z₀ ∉ tile := fun h => by
      have h1 : g₀ • g⁻¹ • g • z₀ = g⁻¹ • g • z₀ := by rw [inv_smul_smul, f₀]
      have h2 : z₀ ∈ noCopy := (noCopy_iff_swap _).2 ⟨g₀, hg₀, f₀⟩
      exact h2 g h
    rw [closure_tile] at hg
    obtain ⟨c1, c2, c3⟩ := hg
    by_cases h1 : (g • z₀).re = 0
    · exact ⟨g, 0, s₁, ⟨a1, a2⟩, h1⟩
    by_cases h2 : (g • z₀).re = 1 / 2
    · exact ⟨g, 1 / 2, s₂, ⟨b1, b2⟩, h2⟩
    have h3 : Complex.normSq (g • z₀ : ℍ) = 1 := by
      by_contra h3
      exact hn ⟨lt_of_le_of_ne c1 (Ne.symm h1), lt_of_le_of_ne c2 h2, lt_of_le_of_ne c3 (Ne.symm h3)⟩
    obtain ⟨k, hk⟩ := exists_turn
    exact ⟨k * g, 1 / 2, s₂, ⟨b1, b2⟩, by rw [mul_smul]; exact hk _ h3⟩
  obtain ⟨v, hv⟩ : ∃ v, v = g • z₀ := ⟨_, rfl⟩
  rw [← hv] at hre
  have fσ : σ • v = v := UpperHalfPlane.ext (by
    rw [hσ.2]
    have r : (v : ℂ).re = v.re := rfl
    refine Complex.ext ?_ ?_
    · simp; rw [hre]; ring
    · simp)
  -- what fixes the point
  have stv : ∀ h : W, h • v = v → h = 1 ∨ h = g * g₀ * g⁻¹ := fun h hh => by
    have h1 : (g⁻¹ * h * g) • z₀ = z₀ := by rw [mul_smul, mul_smul, ← hv, hh, hv, inv_smul_smul]
    rcases hst _ h1 with e | e
    · left; have : h = g * (g⁻¹ * h * g) * g⁻¹ := by group
      rw [this, e]; group
    · right; have : h = g * (g⁻¹ * h * g) * g⁻¹ := by group
      rw [this, e]
  have eσ : σ = g * g₀ * g⁻¹ := (stv σ fσ).resolve_left fun e => by rw [e, chi_one] at hσ; norm_num at hσ
  obtain ⟨r, hr, hr'⟩ := near_stab v
  refine ⟨c, σ, Metric.ball v r, g, ⟨Metric.isOpen_ball, ⟨_, isCompact_closedBall v r, Metric.ball_subset_closedBall⟩, hσ.2, fun z hz => ?_, fun h z hz hh => ?_⟩, hv ▸ Metric.mem_ball_self hr, eσ⟩
  · rw [Metric.mem_ball] at hz ⊢; rwa [← fσ, dist_smul]
  · rw [eσ]; exact stv h (hr' h z (Metric.mem_ball.1 hz) (Metric.mem_ball.1 hh))

end RH.GravityLaw.OnTheWall

#print axioms RH.GravityLaw.OnTheWall.one_swap
#print axioms RH.GravityLaw.OnTheWall.exists_wl
