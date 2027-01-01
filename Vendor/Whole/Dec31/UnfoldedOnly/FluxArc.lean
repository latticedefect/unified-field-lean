import Vendor.Whole.Dec31.UnfoldedOnly.Flux

/-!
# The bonds of the current near the path, on an arc

Fourteenth file of the second half of Root II on the unfolded lattice.

* `Arc`: an arc `[A₀, A₁]` of the circle with a smaller one `[B₀, B₁]` inside it. `ramp`: a function that is `1` near the smaller arc and `0` near the ends of the larger one.
* `blend`: the configuration on the arc, blended into the path outside it. `blend_coupling`: its coupling is bounded by that of the configuration.
* **`flux_good`**: if the points of the arc are, after one common relabelling, within `ρ` of the path, and `h` vanishes outside the smaller arc, then `flx z` is `∫ h' ⟨k(w), w_θ⟩` up to `C (ρ + 1/(n + 1)) (1 + dens₀ V(z))`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.EinsteinLimit (cpl cpl_cz dens₀ motF fderiv_cpl_bonds CutF vf Path cur dθ flux_near per_next im_tileC norm_sq_step_le coe_mem_tileC hasDerivAt_dθ)
open RH.GravityLaw.RootIILimit (sqd)

open scoped Topology ENNReal NNReal ComplexConjugate Real ContDiff

/-- An arc of the circle with a smaller one inside it. -/
structure Arc (L A₀ A₁ B₀ B₁ : ℝ) : Prop where
  a : 0 < A₀
  b : A₀ < B₀
  c : B₀ ≤ B₁
  d : B₁ < A₁
  e : A₁ < L

/-- A function that is `1` near the smaller arc and `0` near the ends of the larger one. -/
def ramp (p q s x : ℝ) : ℝ := max 0 (min 1 (min (x - p) (q - x) * s))

theorem ramp_nonneg (p q s x : ℝ) : 0 ≤ ramp p q s x := le_max_left _ _

theorem ramp_le_one (p q s x : ℝ) : ramp p q s x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem ramp_one {p q s x : ℝ} (h : 1 ≤ min (x - p) (q - x) * s) : ramp p q s x = 1 := by rw [ramp, min_eq_left h, max_eq_right zero_le_one]

theorem ramp_pos {p q s x : ℝ} (hs : 0 < s) (h : ramp p q s x ≠ 0) : p < x ∧ x < q := by
  have h1 : 0 < min (x - p) (q - x) * s := by
    by_contra h2
    exact h (by rw [ramp, max_eq_left ((min_le_right _ _).trans (not_lt.1 h2))])
  have h2 := (pos_iff_pos_of_mul_pos h1).2 hs
  have h3 := min_le_left (x - p) (q - x)
  have h4 := min_le_right (x - p) (q - x)
  constructor <;> linarith

theorem ramp_lip {p q s : ℝ} (hs : 0 ≤ s) (x y : ℝ) : |ramp p q s x - ramp p q s y| ≤ s * |x - y| := by
  have h1 : |min (x - p) (q - x) - min (y - p) (q - y)| ≤ |x - y| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (le_of_eq (by congr 1; ring)) (le_of_eq ?_))
    rw [show q - x - (q - y) = -(x - y) by ring, abs_neg]
  have h2 : |min 1 (min (x - p) (q - x) * s) - min 1 (min (y - p) (q - y) * s)| ≤ s * |x - y| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by rw [sub_self, abs_zero]; positivity) ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg hs, mul_comm]; exact mul_le_mul_of_nonneg_left h1 hs
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by rw [sub_self, abs_zero]; positivity) h2)

set_option maxHeartbeats 1600000 in
/-- **The bonds of the current near the path, on an arc.** -/
theorem flux_good {L σ τ : ℝ} (hL : 0 < L) (hστ : σ ≤ τ) {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) {χ χ₂ : ℂ → ℝ} {K K₂ : Set ℍ} {α β s₀ C₀ : ℝ} (hc : Cut χ χ₂ K K₂ α β s₀ C₀) {U : Set ℂ} (hχ : CutF χ U)
    (hU : ∀ t ∈ Icc σ τ, ∀ θ, w (t, θ) ∈ U) {A₀ A₁ B₀ B₁ : ℝ} (hA : Arc L A₀ A₁ B₀ B₁) (h : Test L) (hh : ∀ x ∈ Icc 0 L, x ∉ Icc B₀ B₁ → h.1 x = 0) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∃ n₀ : ℕ, ∀ t ∈ Icc σ τ, ∀ n ≥ n₀, ∀ (z : Cf n) (g : W) (ρ : ℝ), 0 ≤ ρ → ρ ≤ ρ₀ →
      (∀ j : Fin (n + 1), (j : ℝ) * (L / ((n : ℝ) + 1)) ∈ Icc A₀ A₁ → ‖((g • z j : ℍ) : ℂ) - w (t, j * (L / ((n : ℝ) + 1)))‖ ≤ ρ) →
        |flx L n χ χ₂ α β h z - ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * cur α β (w (t, θ)) (dθ w (t, θ))| ≤ C * (ρ + 1 / ((n : ℝ) + 1)) * (1 + dens₀ L n * coupling z) := by
  obtain ⟨C₁, ρ₁, hC₁, hρ₁, key⟩ := flux_near hL hστ hw hχ hU α β h
  obtain ⟨R, M, ρ₂, hR0, hM0, hρ₂, hb⟩ := hw.exists_bounds hL hχ.isOpen hU
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = min (B₀ - A₀) (A₁ - B₁) / 2 := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; have := hA.b; have := hA.d; have : 0 < min (B₀ - A₀) (A₁ - B₁) := lt_min (by linarith) (by linarith); positivity
  have d1 : 2 * d ≤ B₀ - A₀ := by rw [hd]; linarith [min_le_left (B₀ - A₀) (A₁ - B₁)]
  have d2 : 2 * d ≤ A₁ - B₁ := by rw [hd]; linarith [min_le_right (B₀ - A₀) (A₁ - B₁)]
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (L / (d / 2))
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 24 * (R + 1) ^ 2 + 12 * (M + 2 / d) ^ 2 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  refine ⟨C₁ * (1 + Q + Q * L), min (min ρ₁ ρ₂) (1 / 4), by positivity, by positivity, n₀, fun t ht n hn z g ρ hρ0 hρ hz => ?_⟩
  have r1 : ρ ≤ ρ₁ := hρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have r2 : ρ ≤ ρ₂ := hρ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have r3 : ρ ≤ 1 / 4 := hρ.trans (min_le_right _ _)
  have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨a, ha⟩ : ∃ a, a = L / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have had : a ≤ d / 2 := by
    have h1 : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : L / (d / 2) ≤ (n : ℝ) + 1 := by linarith
    rw [ha, div_le_iff₀ hnp]
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  have hna : ((n : ℝ) + 1) * a = L := by rw [ha]; field_simp
  have hn1 : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    simp at hna
    have := hA.a; have := hA.b; have := hA.c; have := hA.d; have := hA.e
    linarith
  rw [← ha] at hz
  -- the places
  have pl : ∀ j : Fin (n + 1), (j : ℝ) * a ∈ Icc 0 (L - a) := fun j => by
    have h1 : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 j.2
    exact ⟨by positivity, by nlinarith⟩
  have nxt : ∀ j : Fin (n + 1), (j : ℝ) * a < L - a → ((finRotate (n + 1) j : Fin (n + 1)) : ℝ) * a = (j : ℝ) * a + a := fun j hj => by
    have h1 : j ≠ Fin.last n := fun h => by
      rw [h, Fin.val_last] at hj; nlinarith
    rw [coe_finRotate_of_ne_last h1]; push_cast; ring
  have lst : ∀ j : Fin (n + 1), ¬(j : ℝ) * a < L - a → ((finRotate (n + 1) j : Fin (n + 1)) : ℝ) * a = 0 ∧ (j : ℝ) * a = L - a := fun j hj => by
    have h2 := (pl j).2
    have h1 : j = Fin.last n := by
      by_contra h
      have h3 : (j : ℕ) < n := lt_of_le_of_ne (Nat.lt_succ_iff.1 j.2) fun h' => h (Fin.ext h')
      have h4 : (j : ℝ) + 1 ≤ n := by exact_mod_cast h3
      nlinarith
    exact ⟨by rw [h1, finRotate_last]; simp, le_antisymm h2 (not_lt.1 hj)⟩
  -- the blended configuration
  obtain ⟨b, hbd⟩ : ∃ b : ℝ → ℝ, b = ramp (A₀ + d / 2) (A₁ - d / 2) (2 / d) := ⟨_, rfl⟩
  have b0 : ∀ x, 0 ≤ b x := fun x => hbd ▸ ramp_nonneg _ _ _ _
  have b1 : ∀ x, b x ≤ 1 := fun x => hbd ▸ ramp_le_one _ _ _ _
  have bp : ∀ x, b x ≠ 0 → A₀ + d / 2 < x ∧ x < A₁ - d / 2 := fun x hx => ramp_pos (by positivity) (hbd ▸ hx)
  have bo : ∀ x, B₀ - d / 2 ≤ x → x ≤ B₁ + d / 2 → b x = 1 := fun x h1 h2 => by
    rw [hbd]
    refine ramp_one ?_
    have : d ≤ min (x - (A₀ + d / 2)) (A₁ - d / 2 - x) := le_min (by linarith) (by linarith)
    calc (1 : ℝ) ≤ d * (2 / d) := by rw [mul_div_cancel₀ _ hd0.ne']; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
  have bl : ∀ x y, |b x - b y| ≤ 2 / d * |x - y| := fun x y => hbd ▸ ramp_lip (by positivity) x y
  obtain ⟨u, hu⟩ : ∃ u : Fin (n + 1) → ℂ, u = fun j : Fin (n + 1) => w (t, (j : ℝ) * a) := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z' : Cf n, z' = g • z := ⟨_, rfl⟩
  have near : ∀ j : Fin (n + 1), (j : ℝ) * a ∈ Icc A₀ A₁ → ‖(z' j : ℂ) - u j‖ ≤ ρ := fun j hj => by rw [hz', hu]; exact hz j hj
  obtain ⟨v, hv⟩ : ∃ v : Fin (n + 1) → ℂ, v = fun j : Fin (n + 1) => u j + (b ((j : ℝ) * a) : ℂ) * ((z' j : ℂ) - u j) := ⟨_, rfl⟩
  have hvn : ∀ j, ‖v j - u j‖ ≤ ρ := fun j => by
    rw [hv]
    simp only [add_sub_cancel_left]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (b0 _)]
    by_cases h0 : b ((j : ℝ) * a) = 0
    · rw [h0, zero_mul]; exact hρ0
    · obtain ⟨c1, c2⟩ := bp _ h0
      exact (mul_le_of_le_one_left (norm_nonneg _) (b1 _)).trans (near j ⟨by linarith, by linarith⟩)
  have ui : ∀ j, 3 / 4 ≤ (u j).im := fun j => by rw [hu]; exact im_tileC (hw.inside t ht _)
  have uR : ∀ j, ‖u j‖ ≤ R := fun j => by rw [hu]; exact (hb t ht _).1
  have low : ∀ x : ℂ, ∀ j, ‖x - u j‖ ≤ ρ → 1 / 2 ≤ x.im ∧ ‖x‖ ≤ R + 1 := fun x j hx => by
    have a1 := (Complex.abs_im_le_norm _).trans hx
    rw [Complex.sub_im] at a1
    have a2 := norm_add_le (x - u j) (u j)
    rw [sub_add_cancel] at a2
    exact ⟨by linarith [ui j, (abs_le.1 a1).1], by linarith [uR j]⟩
  obtain ⟨y, hy⟩ : ∃ y : Cf n, ∀ j, (y j : ℂ) = v j := ⟨fun j => ⟨v j, by linarith [(low _ j (hvn j)).1]⟩, fun j => rfl⟩
  have inU : ∀ x : ℂ, ∀ j, ‖x - u j‖ ≤ ρ → x ∈ U := fun x j hx => (hb t ht ((j : ℝ) * a)).2.2 x (by rw [hu] at hx; exact hx.trans r2)
  have k1 := key t ht n y ρ hn1 r1 (fun j => by rw [hy, ← ha]; have := hvn j; rw [hu] at this; exact this)
  rw [← ha] at k1
  -- where the blend is the configuration
  have same : ∀ j : Fin (n + 1), b ((j : ℝ) * a) = 1 → y j = z' j := fun j hj => UpperHalfPlane.ext (by rw [hy, hv]; simp only [hj]; push_cast; ring)
  have supp : ∀ j : Fin (n + 1), h.1 ((j : ℝ) * a) ≠ 0 → (j : ℝ) * a ∈ Icc B₀ B₁ := fun j hj => by
    by_contra h1
    exact hj (hh _ ⟨(pl j).1, (pl j).2.trans (by linarith)⟩ h1)
  have inJ : ∀ x, x ∈ Icc (B₀ - d / 2) (B₁ + d / 2) → x ∈ Icc A₀ A₁ := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- the two sums are equal
  have eqs : flx L n χ χ₂ α β h z = dens₀ L n * fderiv ℝ cpl (cz y) (fun j => h.1 ((j : ℝ) * a) • vf χ α β (y j)) := by
    have e1 : ∀ j : Fin (n + 1), h.1 ((j : ℝ) * a) * Tj χ χ₂ α β j z = fderiv ℝ cpl (cz z') (h.1 ((j : ℝ) * a) • Pi.single j (motF α β (z' j))) := fun j => by
      rw [map_smul, smul_eq_mul]
      by_cases h0 : h.1 ((j : ℝ) * a) = 0
      · rw [h0, zero_mul, zero_mul]
      · have h1 := supp j h0
        have h2 : (z' j : ℂ) ∈ U := inU _ j (near j (inJ _ ⟨by linarith [h1.1], by linarith [h1.2]⟩))
        have h3 : z' j ∈ tile := coe_mem_tileC.1 (hχ.inside (subset_tsupport χ (by rw [Function.mem_support, hχ.one _ h2]; exact one_ne_zero)))
        have h4 : g • z ∈ gset j := by rw [← hz']; exact h3
        rw [Tj_of hc h4, ← hz', hχ.one _ h2]; ring
    have e2 : fderiv ℝ cpl (cz z') (fun j => h.1 ((j : ℝ) * a) • motF α β (z' j)) = ∑ j : Fin (n + 1), h.1 ((j : ℝ) * a) * Tj χ χ₂ α β j z := by
      have e3 : (fun j : Fin (n + 1) => h.1 ((j : ℝ) * a) • motF α β (z' j)) = ∑ j : Fin (n + 1), h.1 ((j : ℝ) * a) • (Pi.single j (motF α β (z' j)) : Fin (n + 1) → ℂ) := by
        funext i
        rw [Finset.sum_apply, Finset.sum_eq_single i (fun k _ hk => by rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hk), smul_zero]) fun h => absurd (Finset.mem_univ i) h]
        simp
      rw [e3, map_sum]
      exact Finset.sum_congr rfl fun j _ => (e1 j).symm
    rw [flx, ← ha, ← e2, fderiv_cpl_bonds, fderiv_cpl_bonds]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h0 : h.1 ((l : ℝ) * a) = 0 ∧ h.1 (((finRotate (n + 1) l : Fin (n + 1)) : ℝ) * a) = 0
    · simp only [h0.1, h0.2, zero_smul]
      rw [show ((0, 0) : ℂ × ℂ) = 0 from rfl, map_zero, map_zero]
    · have hmid : ((l : ℝ) * a ∈ Icc (B₀ - d / 2) (B₁ + d / 2)) ∧ (((finRotate (n + 1) l : Fin (n + 1)) : ℝ) * a ∈ Icc (B₀ - d / 2) (B₁ + d / 2)) := by
        by_cases hl : (l : ℝ) * a < L - a
        · rw [nxt l hl]
          rw [nxt l hl] at h0
          have : (l : ℝ) * a ∈ Icc B₀ B₁ ∨ (l : ℝ) * a + a ∈ Icc B₀ B₁ := by
            by_contra hcon
            push Not at hcon
            refine h0 ⟨by by_contra h1; exact hcon.1 (supp l h1), ?_⟩
            by_contra h1
            have := supp (finRotate (n + 1) l) (by rw [nxt l hl]; exact h1)
            rw [nxt l hl] at this
            exact hcon.2 this
          rcases this with h1 | h1 <;> exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩
        · exfalso
          obtain ⟨l1, l2⟩ := lst l hl
          refine h0 ⟨?_, ?_⟩
          · by_contra h1
            have := (supp l h1).2
            have := hA.e; linarith
          · by_contra h1
            have := (supp _ h1).1
            have := hA.a; have := hA.b; linarith
      have s1 := same l (bo _ hmid.1.1 hmid.1.2)
      have s2 := same (finRotate (n + 1) l) (bo _ hmid.2.1 hmid.2.2)
      have v1 : ∀ i : Fin (n + 1), (i : ℝ) * a ∈ Icc (B₀ - d / 2) (B₁ + d / 2) → vf χ α β (z' i) = motF α β (z' i) := fun i hi => by
        rw [vf, hχ.one _ (inU _ i (near i (inJ _ hi))), one_smul]; rfl
      simp only [s1, s2, v1 _ hmid.1, v1 _ hmid.2]
  rw [eqs]
  refine k1.trans ?_
  -- the coupling of the blend
  have hder : ∀ x, HasDerivAt (fun x => w (t, x)) (dθ w (t, x)) x := fun x => by
    have a := hasDerivAt_dθ (Z := w) (t := t) (θ := 0) (s := x) ((hw.smooth (t, 0 + x) ht).of_le (by norm_num))
    simpa only [zero_add] using a
  have du : ∀ l, ‖u (finRotate (n + 1) l) - u l‖ ≤ M * a := fun l => by
    have h1 : u (finRotate (n + 1) l) = w (t, (l : ℝ) * a + a) := by
      rw [hu, ha]
      exact per_next (f := fun x => w (t, x)) (L := L) (fun x => hw.periodic t ht x) l
    rw [h1, hu]
    have h2 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => w (t, x)) (fun x _ => (hder x).hasDerivWithinAt) (fun x _ => (hb t ht x).2.1) (mem_univ ((l : ℝ) * a)) (mem_univ ((l : ℝ) * a + a))
    rwa [add_sub_cancel_left, Real.norm_of_nonneg ha0.le] at h2
  have bond : ∀ l, ManyPoints.gap l y ^ 2 ≤ Q * (ManyPoints.gap l z ^ 2 + a ^ 2) := fun l => by
    have yl := (low _ l (by rw [hy]; exact hvn l : ‖(y l : ℂ) - u l‖ ≤ ρ)).1
    have yl' := (low _ (finRotate (n + 1) l) (by rw [hy]; exact hvn _ : ‖(y (finRotate (n + 1) l) : ℂ) - u (finRotate (n + 1) l)‖ ≤ ρ)).1
    have yl : 1 / 2 ≤ (y l).im := yl
    have yl' : 1 / 2 ≤ (y (finRotate (n + 1) l)).im := yl'
    have g1 : ManyPoints.gap l y ≤ 2 * ‖(y (finRotate (n + 1) l) : ℂ) - y l‖ := by
      have q : 1 / 2 ≤ √((y l).im * (y (finRotate (n + 1) l)).im) := Real.le_sqrt_of_sq_le (by nlinarith)
      have h1 := UpperHalfPlane.dist_le_dist_coe_div_sqrt (y l) (y (finRotate (n + 1) l))
      rw [le_div_iff₀ (by linarith), dist_comm (y l : ℂ), dist_eq_norm] at h1
      have h2 : 0 ≤ ManyPoints.gap l y := dist_nonneg
      have h3 : ManyPoints.gap l y * (1 / 2) ≤ ManyPoints.gap l y * √((y l).im * (y (finRotate (n + 1) l)).im) := mul_le_mul_of_nonneg_left q h2
      have h4 : ManyPoints.gap l y * √((y l).im * (y (finRotate (n + 1) l)).im) ≤ ‖(y (finRotate (n + 1) l) : ℂ) - y l‖ := h1
      linarith
    have g2 : ‖(y (finRotate (n + 1) l) : ℂ) - y l‖ ≤ (M + 2 / d) * a + √2 * (R + 1) * ManyPoints.gap l z := by
      rw [hy, hy]
      have gz : 0 ≤ ManyPoints.gap l z := dist_nonneg
      have p2 : 0 ≤ 2 / d * a := by positivity
      by_cases h0 : b ((l : ℝ) * a) = 0 ∧ b (((finRotate (n + 1) l : Fin (n + 1)) : ℝ) * a) = 0
      · rw [hv]
        simp only [h0.1, h0.2, Complex.ofReal_zero, zero_mul, add_zero]
        have : 0 ≤ √2 * (R + 1) * ManyPoints.gap l z := by positivity
        linarith [du l]
      · have hl : (l : ℝ) * a < L - a := by
          by_contra hl
          obtain ⟨l1, l2⟩ := lst l hl
          refine h0 ⟨?_, ?_⟩
          · by_contra h1; have := (bp _ h1).2; have := hA.e; linarith
          · by_contra h1; have := (bp _ h1).1; have := hA.a; linarith
        rw [nxt l hl] at h0
        have hJ : (l : ℝ) * a ∈ Icc A₀ A₁ ∧ (l : ℝ) * a + a ∈ Icc A₀ A₁ := by
          by_cases h1 : b ((l : ℝ) * a) = 0
          · obtain ⟨c1, c2⟩ := bp _ fun h2 => h0 ⟨h1, h2⟩
            exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
          · obtain ⟨c1, c2⟩ := bp _ h1
            exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        have n1 := near l hJ.1
        have n2 := near (finRotate (n + 1) l) (by rw [nxt l hl]; exact hJ.2)
        have e1 : v (finRotate (n + 1) l) - v l = ((1 - b ((l : ℝ) * a) : ℝ) : ℂ) * (u (finRotate (n + 1) l) - u l) + (b ((l : ℝ) * a) : ℂ) * ((z' (finRotate (n + 1) l) : ℂ) - z' l) +
            ((b (((finRotate (n + 1) l : Fin (n + 1)) : ℝ) * a) - b ((l : ℝ) * a) : ℝ) : ℂ) * ((z' (finRotate (n + 1) l) : ℂ) - u (finRotate (n + 1) l)) := by rw [hv]; push_cast; ring
        have s1 : ‖(z' (finRotate (n + 1) l) : ℂ) - z' l‖ ≤ √2 * (R + 1) * ManyPoints.gap l z := by
          have h1 := norm_sq_step_le (low _ l n1).2 (low _ _ n2).2
          have h2 : dist (z' l) (z' (finRotate (n + 1) l)) = ManyPoints.gap l z := by rw [hz']; exact dist_smul g _ _
          rw [h2] at h1
          refine le_of_sq_le_sq (h1.trans (le_of_eq ?_)) (by positivity)
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        have s2 : |b (((finRotate (n + 1) l : Fin (n + 1)) : ℝ) * a) - b ((l : ℝ) * a)| ≤ 2 / d * a := by
          have := bl (((finRotate (n + 1) l : Fin (n + 1)) : ℝ) * a) ((l : ℝ) * a)
          rwa [nxt l hl, add_sub_cancel_left, abs_of_pos ha0, ← nxt l hl] at this
        rw [e1]
        refine (norm_add₃_le).trans ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith [b1 ((l : ℝ) * a)] : 0 ≤ 1 - b ((l : ℝ) * a)), Real.norm_of_nonneg (b0 _), Real.norm_eq_abs]
        have t1 := mul_le_of_le_one_left (norm_nonneg (u (finRotate (n + 1) l) - u l)) (by linarith [b0 ((l : ℝ) * a)] : 1 - b ((l : ℝ) * a) ≤ 1)
        have t2 := mul_le_of_le_one_left (norm_nonneg ((z' (finRotate (n + 1) l) : ℂ) - z' l)) (b1 ((l : ℝ) * a))
        have t3 := mul_le_mul s2 (n2.trans (r3.trans (by norm_num : (1 : ℝ) / 4 ≤ 1))) (norm_nonneg _) p2
        linarith [du l]
    have g0 : 0 ≤ ManyPoints.gap l y := dist_nonneg
    have g3 := pow_le_pow_left₀ g0 (g1.trans (mul_le_mul_of_nonneg_left g2 (by norm_num))) 2
    refine g3.trans ?_
    obtain ⟨x, hx⟩ : ∃ x, x = ManyPoints.gap l z := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = M + 2 / d := ⟨_, rfl⟩
    rw [hQ, ← hx, ← hm]
    have sq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have i1 : (2 * (m * a + √2 * (R + 1) * x)) ^ 2 ≤ 8 * (m * a) ^ 2 + 8 * (√2 * (R + 1) * x) ^ 2 := by nlinarith [sq_nonneg (m * a - √2 * (R + 1) * x)]
    have i2 : (√2 * (R + 1) * x) ^ 2 = 2 * ((R + 1) ^ 2 * x ^ 2) := by rw [mul_pow, mul_pow, sq2]; ring
    have i3 : 0 ≤ m ^ 2 * x ^ 2 := by positivity
    have i4 : 0 ≤ (R + 1) ^ 2 * a ^ 2 := by positivity
    have i5 : 0 ≤ (R + 1) ^ 2 * x ^ 2 := by positivity
    have i6 : 0 ≤ m ^ 2 * a ^ 2 := by positivity
    rw [i2] at i1
    nlinarith
  have tot : dens₀ L n * coupling y ≤ Q * (dens₀ L n * coupling z) + Q * L := by
    have h1 : coupling y ≤ Q * (coupling z + ((n : ℝ) + 1) * a ^ 2) := by
      calc coupling y ≤ ∑ l, Q * (ManyPoints.gap l z ^ 2 + a ^ 2) := Finset.sum_le_sum fun l _ => bond l
        _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
    have h2 := mul_le_mul_of_nonneg_left h1 (dens_pos hL n).le
    have h3 : dens₀ L n * (((n : ℝ) + 1) * a ^ 2) = L / 2 := by rw [ha, dens₀]; field_simp
    have h4 : 0 ≤ Q * L := by positivity
    calc _ ≤ _ := h2
      _ = Q * (dens₀ L n * coupling z) + Q * (dens₀ L n * (((n : ℝ) + 1) * a ^ 2)) := by ring
      _ ≤ _ := by rw [h3]; nlinarith
  have V0 : 0 ≤ dens₀ L n * coupling z := mul_nonneg (dens_pos hL n).le (coupling_nn z)
  have fin : 1 + dens₀ L n * coupling y ≤ (1 + Q + Q * L) * (1 + dens₀ L n * coupling z) := by nlinarith [mul_nonneg hQ0 V0, mul_nonneg (mul_nonneg hQ0 hL.le) V0, mul_nonneg hQ0 hL.le]
  calc _ ≤ C₁ * (ρ + 1 / ((n : ℝ) + 1)) * ((1 + Q + Q * L) * (1 + dens₀ L n * coupling z)) := mul_le_mul_of_nonneg_left fin (by positivity)
    _ = _ := by ring

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.flux_good
