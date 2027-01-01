import Vendor.Whole.Jan01.OnTheWall.Observe
import Vendor.Whole.Jan01.UnfoldedMomentum.Mean

/-!
# The states sit near the wall, all the points of an arc in one copy

Ninth file on universes that lie on a wall. `fw b J j₀` is `1 − ∏_{j ∈ J} b(z_j)`, read with the point `j₀` near the wall, `b` an even cut-off.

* `far_fw`: it is a function `Far`, with a gradient that does not depend on the number of points.
* `fw_near`, `fw_zero`: where it is not `1` one relabelling carries all the points of the arc into the support of `b`; where one carries them to where `b = 1`, it is `0`.
* **`concW`**: for states of bounded energy whose fields are those of a universe that lies on the wall along the arc, its mean square tends to `0`. Two neighbours in the two sheets of the region are in one copy, because the reflection fixes the universe.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.OnTheWall

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow RH.GravityLaw.UnfoldedOnly
open RH.GravityLaw.EinsteinLimit (obsO site_mem)

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff

variable {N : ℕ} {c : ℝ} {σ : W} {D : Set ℍ}

/-- The product of the cut-offs over an arc. -/
def pw (b : ℂ → ℝ) (J : Finset (Fin (N + 1))) (z : Cf N) : ℝ := ∏ j ∈ J, siteU b j z

/-- **What is far from the wall**: `0` where all the points of the arc are near it in one copy, `1` where not. -/
def fw (D : Set ℍ) (b : ℂ → ℝ) (J : Finset (Fin (N + 1))) (j₀ : Fin (N + 1)) (z : Cf N) : ℝ := 1 - (xt D (fun _ => 1) j₀ (fun z => (pw b J z : ℂ)) z).re

section far
variable (w : Wl c σ D) {b : ℂ → ℝ} {K : Set ℍ} {U : Set ℂ} (hb : CutW σ D b K U) {J : Finset (Fin (N + 1))} {j₀ : Fin (N + 1)} (hj : j₀ ∈ J)
include w hb

theorem pw_ev (z : Cf N) : (pw b J (σ • z) : ℂ) = (((fun _ => 1 : W → ℝ) σ : ℝ) : ℂ) * (pw b J z : ℂ) := by
  have : pw b J (σ • z) = pw b J z := Finset.prod_congr rfl fun j _ => hb.site.even (z j)
  rw [this]; simp

omit w in
theorem pw_01 (z : Cf N) : 0 ≤ pw b J z ∧ pw b J z ≤ 1 := ⟨Finset.prod_nonneg fun _ _ => hb.nonneg _, Finset.prod_le_one (fun _ _ => hb.nonneg _) fun _ _ => hb.le_one _⟩

omit w in
theorem pw_ne {z : Cf N} (h : pw b J z ≠ 0) : ∀ j ∈ J, z j ∈ K := fun j hj => by
  by_contra h1; exact h (Finset.prod_eq_zero hj (hb.site.off _ h1))

theorem fw_of {g : W} {z : Cf N} (hg : g • z ∈ dset D j₀) : fw D b J j₀ z = 1 - pw b J (g • z) := by
  rw [fw, xt_of w sg_one (fun z _ => pw_ev w hb z) hg]; simp

omit w hb in
theorem fw_not {z : Cf N} (h : ¬∃ g : W, g • z ∈ dset D j₀) : fw D b J j₀ z = 1 := by rw [fw, xt_not h]; simp

theorem fw_near {z : Cf N} (h : fw D b J j₀ z ≠ 1) : ∃ g : W, ∀ j ∈ J, g • z j ∈ K := by
  by_cases h1 : ∃ g : W, g • z ∈ dset D j₀
  · obtain ⟨g, hg⟩ := h1
    rw [fw_of w hb hg] at h
    exact ⟨g, pw_ne hb fun h0 => h (by rw [show pw b J (g • z) = 0 from h0, sub_zero])⟩
  · exact absurd (fw_not h1) h

include hj in
theorem fw_zero {z : Cf N} {g : W} (hD : g • z j₀ ∈ D) (h : ∀ j ∈ J, ((g • z j : ℍ) : ℂ) ∈ U) : fw D b J j₀ z = 0 := by
  rw [fw_of w hb (show g • z ∈ dset D j₀ from hD), show pw b J (g • z) = 1 from Finset.prod_eq_one fun j hj => hb.one _ (h j hj), sub_self]

end far

/-- **It is a function `Far`**, with bounds that depend on the cut-off only. -/
theorem far_fw (w : Wl c σ D) {b : ℂ → ℝ} {K : Set ℍ} {U : Set ℂ} (hb : CutW σ D b K U) : ∃ G : ℝ, 0 ≤ G ∧ ∀ (N : ℕ) (J : Finset (Fin (N + 1))) (j₀ : Fin (N + 1)), j₀ ∈ J →
    Far (fw D b J j₀) (1 + G) ∧ ∀ i b' z, ‖DD (dir b') i (fun z => (fw D b J j₀ z : ℂ)) z‖ ≤ G := by
  obtain ⟨-, b1, p1, h1⟩ := dS_bound hb.site.smooth hb.site.cpt hb.site.off 1
  obtain ⟨-, b2, p2, h2⟩ := dS_bound hb.site.smooth hb.site.cpt hb.site.off Complex.I
  refine ⟨b1 + b2, by positivity, fun N J j₀ hj => ?_⟩
  have hE : Ev σ D (fun _ => 1) j₀ (fun z : Cf N => (pw b J z : ℂ)) := fun z _ => pw_ev w hb z
  have pr := prod_site (N := N) (f := fun _ => b) (fun _ => hb.site.smooth)
  have c2 : C2N fun z : Cf N => (pw b J z : ℂ) := (pr J).1
  have off : ∀ z : Cf N, z j₀ ∉ K → (pw b J z : ℂ) = 0 := fun z hz => by
    have : pw b J z = 0 := by by_contra h; exact hz (pw_ne hb h j₀ hj)
    rw [this, Complex.ofReal_zero]
  have cX := c2_xt w sg_one hE hb.site.cpt hb.site.sub off c2
  have real : ∀ z, xt D (fun _ => 1) j₀ (fun z => (pw b J z : ℂ)) z = ((xt D (fun _ => 1) j₀ (fun z => (pw b J z : ℂ)) z).re : ℂ) := fun z => by
    by_cases h : ∃ g : W, g • z ∈ dset D j₀
    · obtain ⟨g, hg⟩ := h; rw [xt_of w sg_one hE hg]; simp
    · rw [xt_not h]; simp
  have e : (fun z => (fw D b J j₀ z : ℂ)) = fun z => 1 + (-1) * xt D (fun _ => 1) j₀ (fun z => (pw b J z : ℂ)) z := by funext z; rw [fw, real z]; push_cast; simp; ring
  have f01 : ∀ z, 0 ≤ fw D b J j₀ z ∧ fw D b J j₀ z ≤ 1 := fun z => by
    by_cases h : ∃ g : W, g • z ∈ dset D j₀
    · obtain ⟨g, hg⟩ := h
      rw [fw_of w hb hg]; have := pw_01 hb (J := J) (g • z); constructor <;> linarith [this.1, this.2]
    · rw [fw_not h]; exact ⟨zero_le_one, le_rfl⟩
  have sm : C2N fun z => (fw D b J j₀ z : ℂ) := by rw [e]; exact C2N.add' contDiffOn_const (cX.const_mul _)
  have kv : ∀ (v : ℂ) (bv : ℝ), 0 ≤ bv → (∀ z : ℍ, |dS b v z| ≤ bv) → ∀ i z, ‖DD v i (fun z : Cf N => (pw b J z : ℂ)) z‖ ≤ bv := fun v bv p hv i z => by
    by_cases hi : i ∈ J
    · have e1 : (fun z : Cf N => (pw b J z : ℂ)) = fun z => (siteU b i z : ℂ) * ((∏ j ∈ J.erase i, siteU b j z : ℝ) : ℂ) := by
        funext z; rw [pw, ← Finset.mul_prod_erase _ _ hi]; push_cast; rfl
      rw [e1, DD_mul (c2_site hb.site.smooth i).c1 (pr (J.erase i)).1.c1, (pr (J.erase i)).2 i (Finset.notMem_erase _ _), mul_zero, add_zero, DD_site hb.site.smooth, if_pos rfl, norm_mul, Complex.norm_real, Complex.norm_real]
      have p0 : 0 ≤ ∏ j ∈ J.erase i, siteU b j z := Finset.prod_nonneg fun _ _ => hb.nonneg _
      have p1 : ‖∏ j ∈ J.erase i, siteU b j z‖ ≤ 1 := by rw [Real.norm_of_nonneg p0]; exact Finset.prod_le_one (fun _ _ => hb.nonneg _) fun _ _ => hb.le_one _
      exact (mul_le_of_le_one_right (norm_nonneg _) p1).trans (hv _)
    · rw [show (fun z : Cf N => (pw b J z : ℂ)) = fun z => ((∏ j ∈ J, siteU b j z : ℝ) : ℂ) from rfl, (pr J).2 i hi, norm_zero]; exact p
  have gr : ∀ i b' z, ‖DD (dir b') i (fun z => (fw D b J j₀ z : ℂ)) z‖ ≤ b1 + b2 := fun i b' z => by
    have c1 : C1N fun _ : Cf N => (1 : ℂ) := contDiffOn_const
    rw [e, DD_add c1 (cX.const_mul _).c1, DD_const, zero_add, DD_smul _ cX.c1, norm_mul, norm_neg, norm_one, one_mul]
    have g1 : gden i (xt D (fun _ => 1) j₀ fun z => (pw b J z : ℂ)) z ≤ (b1 + b2) ^ 2 := by
      have hg := gden_xt w sg_one hE hb.site.cpt hb.site.sub off c2 i z
      rcases xt_cases (j := j₀) hb.site.sub z with ⟨g, h⟩ | h
      · rw [hg.1 g h, gden]
        have a := pow_le_pow_left₀ (norm_nonneg _) (kv 1 b1 p1 h1 i (g • z)) 2
        have a' := pow_le_pow_left₀ (norm_nonneg _) (kv Complex.I b2 p2 h2 i (g • z)) 2
        nlinarith [mul_nonneg p1 p2]
      · rw [hg.2 h]; positivity
    refine le_of_sq_le_sq (le_trans ?_ g1) (by positivity)
    rw [gden]
    cases b'
    · exact le_add_of_nonneg_left (by positivity)
    · exact le_add_of_nonneg_right (by positivity)
  refine ⟨⟨⟨sm, fun g z => ?_, fun z => ?_, fun i b' z => (gr i b' z).trans (by linarith)⟩, fun z => (f01 z).1, fun z => (f01 z).2⟩, gr⟩
  · rw [fw, fw, xt_odd w sg_one hE]; simp
  · rw [abs_of_nonneg (f01 z).1]; linarith [(f01 z).2]

/-! ## The states -/

/-- **The states sit near the wall along the arc, all the points in one copy.** -/
theorem concW (wl : Wl c σ D) {L : ℝ} (hL : 0 < L) {w : ℝ → ℍ} (hw : Continuous w) {A₀ A₁ : ℝ} (h0 : 0 < A₀) (h1 : A₁ < L) (hfix : ∀ θ ∈ Icc A₀ A₁, σ • w θ = w θ) {n : ℝ → ℕ} (hn : Tendsto n (𝓝[>] 0) atTop)
    {y : ∀ ħ, HU (n ħ)} (hy : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖y ħ‖ = 1) {E : ℝ} (hE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ q : QU (n ħ) 1, embU (n ħ) 1 q = y ħ ∧ ((n ħ : ℝ) + 1) * ∑ i, ‖gapC (n ħ) i q‖ ^ 2 ≤ E)
    (hf : ∀ (v : ℕ) (h : Test L), Tendsto (fun ħ => ⟪y ħ, UnfoldedLattice.phaseU (smear L (fun _ => obsO) (n ħ) v h) (y ħ)⟫_ℂ) (𝓝[>] 0) (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (w θ) : ℝ) : ℂ) * Complex.I))))
    {ρ : ℝ} (hρ : 0 < ρ) (hρD : ∀ θ ∈ Icc A₀ A₁, ∀ x : ℍ, dist x (w θ) ≤ 2 * ρ → x ∈ D) :
    ∀ ε > 0, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ ϑ : Cf (n ħ) → ℝ, Continuous ϑ → (∀ z, 0 ≤ ϑ z) → (∀ z, ϑ z ≤ 1) → (∀ z (g : W), (∀ j ∈ arcJ L (n ħ) A₀ A₁, dist (g • z j) (w (j * (L / ((n ħ : ℝ) + 1)))) < ρ) → ϑ z = 0) →
      ∫ z, ϑ z ^ 2 * ‖y ħ z‖ ^ 2 ∂muU (n ħ) ≤ ε := by
  intro ε hε
  obtain ⟨κ, hκ, κ0, κ1⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ A₀ ∧ A₁ ≤ L - κ := ⟨min A₀ (L - A₁), lt_min h0 (by linarith), min_le_left _ _, by linarith [min_le_right A₀ (L - A₁)]⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * (|E| + 1) / ε := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  have hbig : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), M < ρ ^ 2 * ((n ħ : ℝ) + 1) := by
    obtain ⟨k, hk⟩ := exists_nat_gt (M / ρ ^ 2)
    filter_upwards [hn.eventually_ge_atTop k] with ħ h
    have h2 : (k : ℝ) ≤ n ħ := by exact_mod_cast h
    rw [div_lt_iff₀ (by positivity)] at hk
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ρ)
    nlinarith [sq_nonneg ρ]
  filter_upwards [hE, rare hL hw hn hy hE hf hκ hρ (ε / 2) (by positivity), hbig] with ħ hE hA hbig ϑ cϑ ϑ0 ϑ1 hz
  obtain ⟨q, hq, hEq⟩ := hE
  obtain ⟨A, mA, hA1, hA2⟩ := hA
  have iy := integrable_sq (y ħ)
  obtain ⟨G, hG⟩ : ∃ G : Set (Cf (n ħ)), G = {z | M < ((n ħ : ℝ) + 1) * coupling z} := ⟨_, rfl⟩
  have mG : MeasurableSet G := hG ▸ meas_big (N := n ħ) ((n ħ : ℝ) + 1) M
  have bG : ∫ z in G, ‖y ħ z‖ ^ 2 ∂muU (n ħ) ≤ ε / 2 := by
    have h2 := (big_le q (k := (n ħ : ℝ) + 1) (M := M) (by positivity)).trans hEq
    rw [hq, ← hG] at h2
    have h3 : M * (ε / 2) = |E| + 1 := by rw [hM]; field_simp
    have h4 : M * ∫ z in G, ‖y ħ z‖ ^ 2 ∂muU (n ħ) ≤ M * (ε / 2) := by rw [h3]; linarith [le_abs_self E]
    exact le_of_mul_le_mul_left h4 hM0
  have key : ∀ z, z ∉ A → z ∉ G → ϑ z = 0 := fun z hzA hzG => by
    have gp : ∀ i, gap i z ≤ ρ := fun i => by
      have h2 : ((n ħ : ℝ) + 1) * coupling z ≤ M := by rw [hG] at hzG; exact not_lt.1 hzG
      have h3 : gap i z ^ 2 ≤ coupling z := Finset.single_le_sum (f := fun i => gap i z ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
      have hm : (0 : ℝ) < (n ħ : ℝ) + 1 := by positivity
      have h4 : gap i z ^ 2 ≤ ρ ^ 2 := by
        by_contra h5
        have := mul_lt_mul_of_pos_left ((not_le.1 h5).trans_le h3) hm
        nlinarith
      exact le_of_sq_le_sq h4 hρ.le
    have inJ : ∀ j ∈ arcJ L (n ħ) A₀ A₁, (j : ℝ) * (L / ((n ħ : ℝ) + 1)) ∈ Icc A₀ A₁ := fun j hj => mem_arcJ.1 hj
    have sees : ∀ j ∈ arcJ L (n ħ) A₀ A₁, ∃ g : W, dist (g • z j) (w (j * (L / ((n ħ : ℝ) + 1)))) < ρ := fun j hj => hA2 z hzA j ⟨κ0.trans (inJ j hj).1, (inJ j hj).2.trans κ1⟩
    by_cases hJ : (arcJ L (n ħ) A₀ A₁).Nonempty
    · obtain ⟨i₀, hi₀, hmin⟩ := (arcJ L (n ħ) A₀ A₁).exists_min_image (fun j => (j : ℕ)) hJ
      obtain ⟨g, hg⟩ := sees i₀ hi₀
      have st : 0 < L / ((n ħ : ℝ) + 1) := by positivity
      have up : ∀ (k : ℕ) (j : Fin (n ħ + 1)), (j : ℕ) = i₀ + k → j ∈ arcJ L (n ħ) A₀ A₁ → dist (g • z j) (w (j * (L / ((n ħ : ℝ) + 1)))) < ρ := fun k => by
        induction k with
        | zero => intro j hj _; rw [show j = i₀ from Fin.ext (by omega)]; exact hg
        | succ k ih =>
          intro j hj hjJ
          obtain ⟨i, hi⟩ : ∃ i : Fin (n ħ + 1), (i : ℕ) = i₀ + k := ⟨⟨i₀ + k, by have := j.2; omega⟩, rfl⟩
          have hiJ : i ∈ arcJ L (n ħ) A₀ A₁ := mem_arcJ.2 ⟨(inJ i₀ hi₀).1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : (i₀ : ℕ) ≤ i)) st.le), (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : (i : ℕ) ≤ j)) st.le).trans (inJ j hjJ).2⟩
          have h2 := ih i hi hiJ
          have hrot : finRotate (n ħ + 1) i = j := by
            have h3 : (i : ℕ) < n ħ := by have := j.2; omega
            exact Fin.ext (by rw [coe_finRotate_of_ne_last (fun e => by rw [e, Fin.val_last] at h3; omega)]; omega)
          have h3 : dist (z i) (z j) ≤ ρ := by have := gp i; rw [gap, hrot] at this; exact this
          have h4 : g • z j ∈ D := hρD _ (inJ i hiJ) _ (by
            have := dist_triangle (g • z j) (g • z i) (w (i * (L / ((n ħ : ℝ) + 1))))
            rw [dist_smul, dist_comm (z j)] at this; linarith)
          obtain ⟨g', hg'⟩ := sees j hjJ
          have h5 : g' • z j ∈ D := hρD _ (inJ j hjJ) _ (by linarith)
          rcases two_copies (N := 0) (j := 0) (z := fun _ => z j) wl (g := g') (h := g) h5 h4 with e | e
          · rw [e]; exact hg'
          · rw [e, mul_smul, ← hfix _ (inJ j hjJ), dist_smul]; exact hg'
      exact hz z g fun j hj => up ((j : ℕ) - i₀) j (by have := hmin j hj; omega) hj
    · exact hz z 1 fun j hj => absurd ⟨j, hj⟩ hJ
  have pt : ∀ z, ϑ z ^ 2 * ‖y ħ z‖ ^ 2 ≤ A.indicator (fun z => ‖y ħ z‖ ^ 2) z + G.indicator (fun z => ‖y ħ z‖ ^ 2) z := fun z => by
    have a0 : 0 ≤ A.indicator (fun z => ‖y ħ z‖ ^ 2) z := indicator_nonneg (fun _ _ => by positivity) _
    have g0 : 0 ≤ G.indicator (fun z => ‖y ħ z‖ ^ 2) z := indicator_nonneg (fun _ _ => by positivity) _
    have b : ϑ z ^ 2 * ‖y ħ z‖ ^ 2 ≤ ‖y ħ z‖ ^ 2 := mul_le_of_le_one_left (by positivity) (pow_le_one₀ (ϑ0 z) (ϑ1 z))
    by_cases h2 : z ∈ A
    · rw [indicator_of_mem h2]; linarith
    · by_cases h3 : z ∈ G
      · rw [indicator_of_mem h3]; linarith
      · rw [key z h2 h3]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]; linarith
  have i1 := iy.indicator mA
  have i2 := iy.indicator mG
  have h5 := integral_mono_of_nonneg (ae_of_all _ fun z => by positivity) (i1.add i2) (ae_of_all _ pt)
  refine h5.trans ?_
  have e3 : ∫ z, ((A.indicator fun z => ‖y ħ z‖ ^ 2) + G.indicator fun z => ‖y ħ z‖ ^ 2) z ∂muU (n ħ) = ∫ z in A, ‖y ħ z‖ ^ 2 ∂muU (n ħ) + ∫ z in G, ‖y ħ z‖ ^ 2 ∂muU (n ħ) := by
    rw [← integral_indicator mA, ← integral_indicator mG]; exact integral_add i1 i2
  rw [e3]; linarith

end RH.GravityLaw.OnTheWall

#print axioms RH.GravityLaw.OnTheWall.far_fw
#print axioms RH.GravityLaw.OnTheWall.concW
