import Vendor.Whole.Dec25.SymSqEntire.Shimura.Interface
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# `F4` is a fundamental domain of `Γ₁(4) ≅ Γ₀(4)/±1`

`Γ₀(4) = ±Γ₁(4)` and `−1 ∉ Γ₁(4)`, so `Γ₁(4)` is `Γ₀(4)/±1` as a group acting on `ℍ`, and `F4`
(`Vendor/Whole/Dec25/SymSqEntire/Shimura/Interface.lean`) is a fundamental domain for it:

* `exists_smul_mem_F4H`: every `z` is moved into `F4` by `Γ₁(4)`: a point of the orbit of greatest height, moved to
  `|x| ≤ ½` by a translation, has `|4z ± 1| ≥ 1`, or `z/(±4z + 1)` would be higher;
* `im_smul_lt`: on the open quadrilateral `|cz + d| > 1` for every row `(c, d)` with `c ≠ 0`, `4 ∣ c`, `d` odd, so two
  points of it are never equivalent (`eq_one_of_mem_F4o`);
* `isFundamentalDomain_F4`.

**Used by name.** Mathlib: `ModularGroup.tendsto_normSq_coprime_pair`, `CongruenceSubgroup.Gamma1`,
`IsFundamentalDomain.mk''`, the invariance of the hyperbolic area. Tree: `RH.BilliardBound.volume_zero_of_image`,
`volume_line` (`Vendor/Whole/Dec21/BilliardBound/ReflectionGroup.lean`). **New**: the domain.
-/

set_option autoImplicit false

namespace RH.GravityLaw.SymSqEntireProof.Shimura.Unfold

open MeasureTheory Set UpperHalfPlane RH.BilliardBound

open scoped MatrixGroups Pointwise

/-- `Γ₁(4)`. -/
abbrev G4 : Subgroup SL(2, ℤ) := CongruenceSubgroup.Gamma1 4

theorem det_eq (g : SL(2, ℤ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rwa [Matrix.det_fin_two] at h

theorem mem_G4 (g : SL(2, ℤ)) : g ∈ G4 ↔ 4 ∣ g 1 0 ∧ g 1 1 % 4 = 1 := by
  rw [CongruenceSubgroup.Gamma1_mem]
  have h4 : ∀ a : ℤ, ((a : ℤ) : ZMod 4) = 1 ↔ a % 4 = 1 := fun a => by
    rw [show (1 : ZMod 4) = ((1 : ℤ) : ZMod 4) by norm_num, ZMod.intCast_eq_intCast_iff]
    rfl
  have h0 : ((g 1 0 : ℤ) : ZMod 4) = 0 ↔ 4 ∣ g 1 0 := by
    have := ZMod.intCast_zmod_eq_zero_iff_dvd (g 1 0) 4
    simpa using this
  rw [h4, h4, h0]
  constructor
  · rintro ⟨-, h, h'⟩; exact ⟨h', h⟩
  · rintro ⟨⟨k, hk⟩, h'⟩
    refine ⟨?_, h', ⟨k, hk⟩⟩
    have hd := det_eq g
    rw [hk] at hd
    have e : g 1 1 = 4 * (g 1 1 / 4) + 1 := by omega
    have : g 0 0 = 4 * (g 0 1 * k - g 0 0 * (g 1 1 / 4)) + 1 := by
      linear_combination hd - g 0 0 * e
    omega

theorem coe_sl (g : SL(2, ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) = ((g 0 0 : ℤ) * (z : ℂ) + (g 0 1 : ℤ)) / ((g 1 0 : ℤ) * (z : ℂ) + (g 1 1 : ℤ)) := by
  rw [coe_specialLinearGroup_apply]
  simp

theorem im_sl (g : SL(2, ℤ)) (z : ℍ) :
    (g • z).im = z.im / Complex.normSq ((g 1 0 : ℤ) * (z : ℂ) + (g 1 1 : ℤ)) := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]

theorem normSq_row_pos (g : SL(2, ℤ)) (z : ℍ) : 0 < Complex.normSq ((g 1 0 : ℤ) * (z : ℂ) + (g 1 1 : ℤ)) := by
  have h := (g • z).im_pos
  rw [im_sl] at h
  exact (div_pos_iff_of_pos_left z.im_pos).1 h

/-! ## The measure -/

instance : SMulInvariantMeasure SL(2, ℤ) ℍ volume :=
  ⟨fun g _ hs => (measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ g) (volume : Measure ℍ)).measure_preimage
    hs.nullMeasurableSet⟩

instance : ContinuousConstSMul SL(2, ℤ) ℍ :=
  ⟨fun g => continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g)⟩

/-! ## The domain in `ℍ` -/

/-- `F4` as a set of points of `ℍ`. -/
def F4H : Set ℍ := {z | (z : ℂ) ∈ F4}

/-- The open quadrilateral. -/
def F4o : Set ℍ := {z | |z.re| < 1 / 2 ∧ 1 < Complex.normSq (4 * (z : ℂ) - 1) ∧ 1 < Complex.normSq (4 * (z : ℂ) + 1)}

theorem isClosed_F4H : IsClosed F4H := by
  have e : F4H = {z : ℍ | |z.re| ≤ 1 / 2} ∩ ({z : ℍ | 1 ≤ Complex.normSq (4 * (z : ℂ) - 1)} ∩
      {z : ℍ | 1 ≤ Complex.normSq (4 * (z : ℂ) + 1)}) := by
    ext z
    exact ⟨fun h => h.2, fun h => ⟨z.im_pos, h⟩⟩
  rw [e]
  have hc : Continuous fun z : ℍ => (z : ℂ) := continuous_coe
  refine (isClosed_le (continuous_re.abs) continuous_const).inter
    ((isClosed_le continuous_const ?_).inter (isClosed_le continuous_const ?_))
  · exact Complex.continuous_normSq.comp ((continuous_const.mul hc).sub continuous_const)
  · exact Complex.continuous_normSq.comp ((continuous_const.mul hc).add continuous_const)

/-- The arithmetic of the rows: outside the two discs, `|kw + d| > 1` for `k ≠ 0`, `d` odd. -/
theorem core_row {X Y : ℝ} {k d : ℤ} (hk : 1 ≤ k) (hd : d % 2 = 1) (h0 : 0 ≤ X) (h2 : X < 2)
    (h : 1 < (X - 1) ^ 2 + Y ^ 2) : 1 < (k * X + d) ^ 2 + (k * Y) ^ 2 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hY : 2 * X - X ^ 2 < Y ^ 2 := by nlinarith
  have h1 : (d : ℝ) ^ 2 + 2 * (k * (k + d)) * X < (k * X + d) ^ 2 + (k * Y) ^ 2 := by
    have : (k : ℝ) ^ 2 * (2 * X - X ^ 2) < k ^ 2 * Y ^ 2 := by
      have : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      exact mul_lt_mul_of_pos_left hY this
    nlinarith
  have sq1 : ∀ m : ℤ, m % 2 = 1 → (1 : ℝ) ≤ (m : ℝ) ^ 2 := fun m hm => by
    have h0 : m ≠ 0 := by rintro rfl; simp at hm
    have : (1 : ℤ) ≤ m ^ 2 := by have := sq_pos_of_ne_zero h0; omega
    exact_mod_cast this
  rcases le_or_gt 0 (k + d) with hs | hs
  · have hs' : (0 : ℝ) ≤ (k : ℝ) + d := by exact_mod_cast hs
    have := sq1 d hd
    have : 0 ≤ 2 * ((k : ℝ) * (k + d)) * X := by positivity
    linarith
  · have hs' : (k : ℝ) + d < 0 := by exact_mod_cast hs
    have h3 := sq1 (d + 2 * k) (by omega)
    push_cast at h3
    have hneg : (k : ℝ) * (k + d) < 0 := mul_neg_of_pos_of_neg (by linarith) hs'
    nlinarith

theorem row_gt_one {X Y : ℝ} {k d : ℤ} (hk : k ≠ 0) (hd : d % 2 = 1) (hX : |X| < 2)
    (h1 : 1 < (X - 1) ^ 2 + Y ^ 2) (h2 : 1 < (X + 1) ^ 2 + Y ^ 2) : 1 < (k * X + d) ^ 2 + (k * Y) ^ 2 := by
  obtain ⟨a, b⟩ := abs_lt.1 hX
  have pos : ∀ (k d : ℤ), 1 ≤ k → d % 2 = 1 → 1 < (k * X + d) ^ 2 + (k * Y) ^ 2 := by
    intro k d hk hd
    rcases le_total 0 X with h | h
    · exact core_row hk hd h b h1
    · have := core_row (X := -X) (Y := Y) (k := k) (d := -d) hk (by omega) (by linarith) (by linarith) (by nlinarith)
      push_cast at this
      nlinarith
  rcases lt_or_gt_of_ne hk with h | h
  · have := pos (-k) (-d) (by omega) (by omega)
    push_cast at this
    nlinarith
  · exact pos k d (by omega) hd

/-- `|cz + d|²` in the coordinates `w = 4z`. -/
theorem normSq_row {k d : ℤ} (z : ℂ) : Complex.normSq (((4 * k : ℤ) : ℂ) * z + (d : ℂ)) =
    (k * (4 * z.re) + d) ^ 2 + (k * (4 * z.im)) ^ 2 := by
  simp [Complex.normSq_apply]
  ring

theorem normSq_sub (z : ℂ) : Complex.normSq (4 * z - 1) = (4 * z.re - 1) ^ 2 + (4 * z.im) ^ 2 := by
  simp [Complex.normSq_apply]; ring

theorem normSq_add (z : ℂ) : Complex.normSq (4 * z + 1) = (4 * z.re + 1) ^ 2 + (4 * z.im) ^ 2 := by
  simp [Complex.normSq_apply]; ring

/-- On the open quadrilateral every row with `c ≠ 0` lowers the height. -/
theorem im_smul_lt {z : ℍ} (hz : z ∈ F4o) {g : SL(2, ℤ)} (hg : g ∈ G4) (hc : g 1 0 ≠ 0) : (g • z).im < z.im := by
  obtain ⟨⟨k, hk⟩, hd⟩ := (mem_G4 g).1 hg
  obtain ⟨h1, h2, h3⟩ := hz
  rw [normSq_sub] at h2
  rw [normSq_add] at h3
  rw [im_sl, hk, normSq_row]
  have := row_gt_one (X := 4 * z.re) (Y := 4 * z.im) (k := k) (d := g 1 1) (by rintro rfl; exact hc (by simpa using hk))
    (by omega) (by rw [abs_mul]; norm_num; linarith) h2 h3
  exact div_lt_self z.im_pos this

/-- A row with `c = 0` in `Γ₁(4)` is a translation. -/
theorem of_c_zero {g : SL(2, ℤ)} (hg : g ∈ G4) (hc : g 1 0 = 0) : g 0 0 = 1 ∧ g 1 1 = 1 := by
  obtain ⟨-, hd⟩ := (mem_G4 g).1 hg
  have h := det_eq g
  rw [hc, mul_zero, sub_zero] at h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨a, b⟩
  · rw [b] at hd; norm_num at hd

theorem re_of_c_zero {g : SL(2, ℤ)} (hg : g ∈ G4) (hc : g 1 0 = 0) (z : ℍ) :
    (g • z).re = z.re + (g 0 1 : ℤ) ∧ (g • z).im = z.im := by
  obtain ⟨h0, h1⟩ := of_c_zero hg hc
  have e : ((g • z : ℍ) : ℂ) = (z : ℂ) + (g 0 1 : ℤ) := by rw [coe_sl, h0, h1, hc]; simp
  constructor
  · have := congrArg Complex.re e; simpa using this
  · have := congrArg Complex.im e; simpa using this

theorem eq_one_of_mem_F4o {z : ℍ} (hz : z ∈ F4o) {g : SL(2, ℤ)} (hg : g ∈ G4) (hgz : g • z ∈ F4o) : g = 1 := by
  have hc : g 1 0 = 0 := by
    by_contra hc
    have a := im_smul_lt hz hg hc
    have hc' : (g⁻¹) 1 0 ≠ 0 := by
      rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
      simpa using hc
    have b := im_smul_lt hgz (inv_mem hg) hc'
    rw [inv_smul_smul] at b
    exact lt_asymm a b
  obtain ⟨h0, h1⟩ := of_c_zero hg hc
  have e := (re_of_c_zero hg hc z).1
  have hz1 := abs_lt.1 hz.1
  have hz2 := abs_lt.1 hgz.1
  rw [e] at hz2
  have hb : g 0 1 = 0 := by
    have a : ((-1 : ℤ) : ℝ) < (g 0 1 : ℤ) := by push_cast; linarith
    have b : ((g 0 1 : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 a
    have := Int.cast_lt.1 b
    omega
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h0, h1, hc, hb]

/-! ## Every orbit meets `F4` -/

/-- `[[1, n], [0, 1]]`. -/
def tr (n : ℤ) : SL(2, ℤ) := ⟨!![1, n; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- `[[1, 0], [4k, 1]]`. -/
def lo (k : ℤ) : SL(2, ℤ) := ⟨!![1, 0; 4 * k, 1], by simp [Matrix.det_fin_two]⟩

theorem tr_mem (n : ℤ) : tr n ∈ G4 := (mem_G4 _).2 (by simp [tr])

theorem lo_mem (k : ℤ) : lo k ∈ G4 := (mem_G4 _).2 (by simp [lo])

theorem re_tr (n : ℤ) (z : ℍ) : (tr n • z).re = z.re + n ∧ (tr n • z).im = z.im := by
  have := re_of_c_zero (tr_mem n) (by simp [tr]) z
  simpa [tr] using this

/-- An orbit has a highest point. -/
theorem exists_max (z : ℍ) : ∃ g ∈ G4, ∀ g' ∈ G4, (g' • z).im ≤ (g • z).im := by
  let s : Set (Fin 2 → ℤ) := (fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ) 1) '' (G4 : Set SL(2, ℤ))
  have hs : s.Nonempty := ⟨_, 1, one_mem _, rfl⟩
  obtain ⟨_, ⟨g, hg, rfl⟩, hp⟩ := Filter.Tendsto.exists_within_forall_le hs (ModularGroup.tendsto_normSq_coprime_pair z)
  refine ⟨g, hg, fun g' hg' => ?_⟩
  rw [im_sl, im_sl]
  exact div_le_div_of_nonneg_left z.im_pos.le (normSq_row_pos g z) (hp _ ⟨g', hg', rfl⟩)

theorem exists_smul_mem_F4H (z : ℍ) : ∃ g ∈ G4, g • z ∈ F4H := by
  obtain ⟨g, hg, hmax⟩ := exists_max z
  set n : ℤ := -round (g • z).re with hn
  set w : ℍ := (tr n * g) • z with hw
  have hw' : w = tr n • (g • z) := mul_smul _ _ _
  have him : w.im = (g • z).im := by rw [hw']; exact (re_tr n _).2
  have hre : |w.re| ≤ 1 / 2 := by
    rw [hw', (re_tr n _).1, hn]
    push_cast
    rw [← sub_eq_add_neg]
    exact abs_sub_round _
  have hlow : ∀ k : ℤ, 1 ≤ Complex.normSq (((4 * k : ℤ) : ℂ) * (w : ℂ) + ((1 : ℤ) : ℂ)) := by
    intro k
    have h := hmax (lo k * (tr n * g)) (mul_mem (lo_mem k) (mul_mem (tr_mem n) hg))
    rw [mul_smul, ← hw, ← him, im_sl] at h
    have hp := normSq_row_pos (lo k) w
    have e0 : lo k 1 0 = 4 * k := by simp [lo]
    have e1 : lo k 1 1 = 1 := by simp [lo]
    rw [e0, e1] at h hp
    rw [div_le_iff₀ hp] at h
    by_contra hlt
    push Not at hlt
    nlinarith [w.im_pos]
  refine ⟨tr n * g, mul_mem (tr_mem n) hg, w.im_pos, hre, ?_, ?_⟩
  · have := hlow (-1)
    rw [normSq_row] at this
    show 1 ≤ Complex.normSq (4 * (w : ℂ) - 1)
    rw [normSq_sub]
    push_cast at this
    nlinarith
  · have := hlow 1
    rw [normSq_row] at this
    show 1 ≤ Complex.normSq (4 * (w : ℂ) + 1)
    rw [normSq_add]
    push_cast at this
    nlinarith

/-! ## The boundary is null -/

theorem volume_boundary : volume (F4H \ F4o) = 0 := by
  apply volume_zero_of_image
  have h1 : volume (Metric.sphere (1 / 4 : ℂ) (1 / 4)) = 0 := Measure.addHaar_sphere volume _ _
  have h2 : volume (Metric.sphere (-1 / 4 : ℂ) (1 / 4)) = 0 := Measure.addHaar_sphere volume _ _
  refine measure_mono_null ?_ (measure_union_null (volume_line (1 / 2)) (measure_union_null (volume_line (-1 / 2))
    (measure_union_null h1 h2)))
  have sph : ∀ a z : ℂ, Complex.normSq (4 * (z - a)) = 1 → z ∈ Metric.sphere a (1 / 4) := by
    intro a z h
    rw [mem_sphere_iff_norm]
    rw [Complex.normSq_eq_norm_sq, norm_mul] at h
    norm_num at h
    have := norm_nonneg (z - a)
    rcases h with h | h <;> linarith
  rintro _ ⟨z, ⟨⟨-, ha, hb, hc⟩, hn⟩, rfl⟩
  by_cases h1 : |z.re| < 1 / 2
  · by_cases h2 : 1 < Complex.normSq (4 * (z : ℂ) - 1)
    · have h3 : ¬ 1 < Complex.normSq (4 * (z : ℂ) + 1) := fun h3 => hn ⟨h1, h2, h3⟩
      refine Or.inr (Or.inr (Or.inr (sph _ _ ?_)))
      rw [show 4 * ((z : ℂ) - -1 / 4) = 4 * (z : ℂ) + 1 by ring]
      exact le_antisymm (not_lt.1 h3) hc
    · refine Or.inr (Or.inr (Or.inl (sph _ _ ?_)))
      rw [show 4 * ((z : ℂ) - 1 / 4) = 4 * (z : ℂ) - 1 by ring]
      exact le_antisymm (not_lt.1 h2) hb
  · have e : |z.re| = 1 / 2 := le_antisymm ha (not_lt.1 h1)
    rcases eq_or_eq_neg_of_abs_eq e with h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ?_)
      show z.re = -1 / 2
      rw [h]; ring

/-- **`F4` is a fundamental domain of `Γ₁(4) ≅ Γ₀(4)/±1`.** -/
theorem isFundamentalDomain_F4 : IsFundamentalDomain G4 F4H (volume : Measure ℍ) := by
  refine IsFundamentalDomain.mk'' isClosed_F4H.measurableSet.nullMeasurableSet ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun z => ?_
    obtain ⟨g, hg, h⟩ := exists_smul_mem_F4H z
    exact ⟨⟨g, hg⟩, h⟩
  · intro g hg
    have hB := volume_boundary
    have hB' : volume (g • (F4H \ F4o)) = 0 := by rw [measure_smul]; exact hB
    refine measure_mono_null ?_ (measure_union_null hB' hB)
    rintro z ⟨h1, h2⟩
    by_cases hz : z ∈ F4o
    · left
      rw [mem_smul_set_iff_inv_smul_mem] at h1 ⊢
      refine ⟨h1, fun h3 => hg ?_⟩
      have := eq_one_of_mem_F4o hz (g := ((g⁻¹ : G4) : SL(2, ℤ))) (g⁻¹).2 h3
      exact inv_eq_one.1 (Subtype.ext this)
    · exact Or.inr ⟨h2, hz⟩
  · exact fun g => (measurePreserving_smul g (volume : Measure ℍ)).quasiMeasurePreserving

end RH.GravityLaw.SymSqEntireProof.Shimura.Unfold

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.Unfold.isFundamentalDomain_F4
