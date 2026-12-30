import Vendor.Whole.Dec30.WaveSystem.TrackG1.ExpL
import Vendor.Whole.Dec30.WaveSystem.TrackG1.LineShift
import Vendor.Whole.Dec30.WaveSystem.TrackG1.FourierSide
import Vendor.Whole.Dec30.WaveSystem.TrackE1.ProfileSpace
import Vendor.Whole.Dec30.WaveSystem.TrackD1.Orthogonal

/-!
# Wave system, layer L5, Track G1, module 6: `D₊ ⊥ D₋` — `scat_orth`

**Tree hits used by name** (found-table in module 1).
* `TrackB/HalfLine.lean`: **`DmL2`**, `mem_DmL2`, **`mem_DmL2_orth_iff`**, `transl_mem_DmL2`, `expL2`, `expL2_mem_orth`,
  `expL2_ne_zero`. `TrackB/Translation.lean`: `transl`, `coeFn_transl`, `transl_add`, `transl_zero`, `ae_eq_comp_sub`.
* `TrackF2/TransRep.lean`: **`scat`**, **`outRep_eq_scat`**, `inRep`, `outRep`; `TrackF2/Energy.lean`: `En`.
* `TrackD1/Orthogonal.lean`: **`ofRealProfile`** (a real test function as a profile).
* `TrackE1/ProfileSpace.lean`: the vector space of profiles (`Q − λ • Q₀`).
* Modules 1, 4, 5: `expL`, `inner_expL`, `expL_mem_DmL2`, `expL_ne_zero`; **`line_eq_zero`**; `profL`, `coeFn_profL`,
  **`inner_scat_profL_line`**; module 3: `halfT_supp`, `conjP_supp`, `reflT_supp`, `hhat_reflT`.
* Mathlib: **`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`** (the fundamental lemma on an open set),
  `IsCompact.exists_isMinOn`, `MemLp.locallyIntegrable`, `Submodule.inner_left_of_mem_orthogonal`,
  `integral_Iic_eq_integral_Iio`, `setIntegral_eq_integral_of_forall_compl_eq_zero`.

**Here.**
* **`inner_scat_test`** (step A, the contour): for profiles `P` vanishing on `(−∞, ε)`, `ε > 0`, and `Q` vanishing on
  `(0, ∞)` with `ĥ_Q(−½) = ∫ k_Q(u) e^{u/2} du = 0`: `⟪k_P, scat k_Q⟫ = 0`. `inner_expL_profL`: `⟪expL, k_Q⟫ = ĥ_Q(−½)`.
* **`exists_sub_mem_orth_of`** (step B, general): if `f₀ ⊥ scat k_Q` for every constrained test profile `Q` on `(−∞, 0]`,
  then `scat⁻¹ f₀ ∈ DmL2ᗮ + ℂ expL`; **`inner_scat_eq_zero_of`**: and then `f₀ ⊥ scat g` for every constrained
  `g ∈ DmL2`. The test functions `χ` supported in `(−∞, 0)` either all satisfy the constraint, or one, `χ₀`, does not, and
  `χ − λχ₀` does; the fundamental lemma on `(−∞, 0)` reads off the support. **`exists_sub_mem_orth`**: the case
  `f₀ = ψ`, a test function supported in `(0, ∞)` (step A).
* **`scat_mem_DmL2`** (step C): `g ∈ DmL2`, `⟪expL, g⟫ = 0` ⟹ `scat g ∈ DmL2`, by the fundamental lemma on `(0, ∞)`.
* **`scat_orth`**: `f ∈ DmL2ᗮ → g ∈ DmL2 → ⟪expL, g⟫ = 0 → ⟪f, scat g⟫ = 0`, Track G2's `ScatOrth`.
* **`Dp_orth_Dm`**: for `x, y ∈ En` with `outRep x ∈ DmL2ᗮ`, `inRep y ∈ DmL2`, `⟪expL, inRep y⟫ = 0`: `⟪x, y⟫ = 0`, by
  `outRep_eq_scat`: `D₊ = outRep⁻¹(L²[0,∞)) ⊥ D₋ = inRep⁻¹(L²(−∞,0] ∩ expLᗮ)`.
* **`exists_nontrivial`**: nonzero `f`, `g` satisfying the hypotheses (`f = e_{−1}` of Track B, `g = transl(−1) expL −
  e^{−1/2} expL`).

No density argument is needed: both slots are reduced to test functions by the fundamental lemma, and the one constraint is
handled by subtracting a multiple of a single test function that violates it.

**What is not here.** Resonance vectors (modules 7–9).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackG1

open MeasureTheory Set Filter Complex
open scoped Topology Real ContDiff ComplexConjugate InnerProductSpace

open RH.WaveSystem.TrackB (L2R DmL2 mem_DmL2 mem_DmL2_orth_iff transl)
open RH.WaveSystem.TrackF2 (scat En inRep outRep)
open RH.WaveSystem (Profile hhat)
open RH.WaveSystem.TrackD1 (ofRealProfile)

/-! ## 1. Test functions -/

theorem ofRealProfile_k (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (u : ℝ) :
    (ofRealProfile g hg hc).k u = (g u : ℂ) := rfl

/-- **Pairing with a real test function**: `⟪k_g, v⟫ = ∫ g • v`. -/
theorem inner_profL_ofReal (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (v : L2R) :
    ⟪profL (ofRealProfile g hg hc), v⟫_ℂ = ∫ x, g x • (v : ℝ → ℂ) x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_profL (ofRealProfile g hg hc)] with x hx
  rw [hx, RCLike.inner_apply, ofRealProfile_k, Complex.conj_ofReal, Complex.real_smul]
  ring

/-- A compact support inside `(0, ∞)` stays away from `0`. -/
theorem exists_pos_supp {g : ℝ → ℝ} (hc : HasCompactSupport g) (hU : tsupport g ⊆ Ioi 0) :
    ∃ ε > 0, ∀ u, g u ≠ 0 → ε ≤ u := by
  rcases (tsupport g).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun u hu => ?_⟩
    have := subset_tsupport g (Function.mem_support.mpr hu)
    rw [h] at this
    exact absurd this (Set.notMem_empty _)
  · obtain ⟨u₀, hu₀, hmin⟩ := hc.isCompact.exists_isMinOn h continuousOn_id
    exact ⟨u₀, hU hu₀, fun u hu => hmin (subset_tsupport g (Function.mem_support.mpr hu))⟩

theorem supp_le_of_tsupport {g : ℝ → ℝ} (hU : tsupport g ⊆ Iio 0) : ∀ u, g u ≠ 0 → u ≤ 0 :=
  fun _ hu => (hU (subset_tsupport g (Function.mem_support.mpr hu))).le

theorem ofReal_supp_ge {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {ε : ℝ}
    (h : ∀ u, g u ≠ 0 → ε ≤ u) : ∀ u, (ofRealProfile g hg hc).k u ≠ 0 → ε ≤ u :=
  fun u hu => h u fun h0 => hu (by rw [ofRealProfile_k, h0, Complex.ofReal_zero])

theorem ofReal_supp_le {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (h : ∀ u, g u ≠ 0 → u ≤ 0) : ∀ u, (ofRealProfile g hg hc).k u ≠ 0 → u ≤ 0 :=
  fun u hu => h u fun h0 => hu (by rw [ofRealProfile_k, h0, Complex.ofReal_zero])

theorem profL_sub_smul (Q Q₀ : Profile) (l : ℂ) : profL (Q - l • Q₀) = profL Q - l • profL Q₀ := by
  apply Lp.ext
  filter_upwards [coeFn_profL (Q - l • Q₀), coeFn_profL Q, coeFn_profL Q₀,
    Lp.coeFn_sub (profL Q) (l • profL Q₀), Lp.coeFn_smul l (profL Q₀)] with x h1 h2 h3 h4 h5
  rw [h1, h4, Pi.sub_apply, h5, Pi.smul_apply, h2, h3]
  rfl

/-! ## 2. Step A: the contour, on test functions -/

/-- **`⟪expL, k_Q⟫ = ĥ_Q(−½)`** for `k_Q` vanishing on `(0, ∞)`. -/
theorem inner_expL_profL {Q : Profile} (hQ : ∀ u, Q.k u ≠ 0 → u ≤ 0) :
    ⟪expL, profL Q⟫_ℂ = hhat Q (-(1 / 2)) := by
  rw [inner_expL]
  have e1 : ∫ u in Iio (0 : ℝ), ((Real.exp (u / 2) : ℝ) : ℂ) * (profL Q : ℝ → ℂ) u =
      ∫ u in Iio (0 : ℝ), Q.k u * cexp (-(-(1 / 2) * (u : ℂ))) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (coeFn_profL Q)] with u hu
    rw [hu, Complex.ofReal_exp, mul_comm]
    congr 2
    push_cast
    ring
  rw [e1, ← integral_Iic_eq_integral_Iio]
  unfold hhat
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
  have hpos : 0 < u := not_le.mp hu
  by_contra hne
  exact absurd (hQ u (left_ne_zero_of_mul hne)) (not_le.mpr hpos)

/-- **Step A**: for `k_P = 0` on `(−∞, ε)`, `ε > 0`, `k_Q = 0` on `(0, ∞)` and `ĥ_Q(−½) = 0`, `⟪k_P, scat k_Q⟫ = 0`. -/
theorem inner_scat_test {P Q : Profile} {ε : ℝ} (hε : 0 < ε) (hP : ∀ u, P.k u ≠ 0 → ε ≤ u)
    (hQ : ∀ u, Q.k u ≠ 0 → u ≤ 0) (h0 : hhat Q (-(1 / 2)) = 0) : ⟪profL P, scat (profL Q)⟫_ℂ = 0 := by
  have h1 : hhat (reflT Q) 1 = 0 := by
    rw [hhat_reflT]
    convert h0 using 2
    norm_num
  rw [inner_scat_profL_line, line_eq_zero _ _ hε (halfT_supp (conjP_supp hP)) (reflT_supp hQ) h1, mul_zero]

/-! ## 3. Step B: `scat⁻¹ ψ ∈ DmL2ᗮ + ℂ expL` -/

theorem inner_symm_scat (a b : L2R) : ⟪a, scat b⟫_ℂ = ⟪scat.symm a, b⟫_ℂ := by
  calc ⟪a, scat b⟫_ℂ = ⟪scat (scat.symm a), scat b⟫_ℂ := by rw [LinearIsometryEquiv.apply_symm_apply]
    _ = ⟪scat.symm a, b⟫_ℂ := LinearIsometryEquiv.inner_map_map scat _ _

/-- **Step B, general form**: if `f₀` is orthogonal to `scat k_Q` for every test profile `Q` on `(−∞, 0]` with
`⟪expL, k_Q⟫ = 0`, then `scat⁻¹ f₀ − c · expL` vanishes on `(−∞, 0)` for some `c`. -/
theorem exists_sub_mem_orth_of (f₀ : L2R)
    (hA : ∀ Q : Profile, (∀ u, Q.k u ≠ 0 → u ≤ 0) → ⟪expL, profL Q⟫_ℂ = 0 → ⟪f₀, scat (profL Q)⟫_ℂ = 0) :
    ∃ c : ℂ, scat.symm f₀ - c • expL ∈ DmL2ᗮ := by
  set w := scat.symm f₀ with hw
  -- the pairing of `w` with a test profile on `(−∞, 0]`
  have hpair : ∀ Q : Profile, ⟪profL Q, w⟫_ℂ = conj ⟪f₀, scat (profL Q)⟫_ℂ := by
    intro Q
    rw [inner_symm_scat, inner_conj_symm]
  -- the fundamental lemma on `(−∞, 0)`
  have hfund : ∀ v : L2R, (∀ χ : ℝ → ℝ, ∀ (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ), tsupport χ ⊆ Iio 0 →
      ⟪profL (ofRealProfile χ hχ hcχ), v⟫_ℂ = 0) → v ∈ DmL2ᗮ := by
    intro v hv
    rw [mem_DmL2_orth_iff]
    have h := isOpen_Iio.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (volume : Measure ℝ))
      (f := (v : ℝ → ℂ)) (((Lp.memLp v).locallyIntegrable (by norm_num)).locallyIntegrableOn _)
      (fun χ hχ hcχ hsub => by rw [← inner_profL_ofReal χ hχ hcχ]; exact hv χ hχ hcχ hsub)
    filter_upwards [h] with x hx hneg
    exact hx hneg
  by_cases hall : ∀ χ : ℝ → ℝ, ∀ (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ), tsupport χ ⊆ Iio 0 →
      ⟪expL, profL (ofRealProfile χ hχ hcχ)⟫_ℂ = 0
  · refine ⟨0, ?_⟩
    rw [zero_smul, sub_zero]
    refine hfund w fun χ hχ hcχ hsub => ?_
    rw [hpair, hA _ (ofReal_supp_le hχ hcχ (supp_le_of_tsupport hsub)) (hall χ hχ hcχ hsub), map_zero]
  · push Not at hall
    obtain ⟨χ₀, hχ₀, hc₀, hsub₀, ha₀⟩ := hall
    set Q₀ := ofRealProfile χ₀ hχ₀ hc₀ with hQ₀
    have hQ₀s : ∀ u, Q₀.k u ≠ 0 → u ≤ 0 := ofReal_supp_le hχ₀ hc₀ (supp_le_of_tsupport hsub₀)
    set a₀ := ⟪expL, profL Q₀⟫_ℂ with ha₀def
    have ha₀c : conj a₀ ≠ 0 := (map_ne_zero _).mpr ha₀
    refine ⟨⟪profL Q₀, w⟫_ℂ / conj a₀, hfund _ fun χ hχ hcχ hsub => ?_⟩
    set Q := ofRealProfile χ hχ hcχ with hQ
    have hQs : ∀ u, Q.k u ≠ 0 → u ≤ 0 := ofReal_supp_le hχ hcχ (supp_le_of_tsupport hsub)
    set l : ℂ := ⟪expL, profL Q⟫_ℂ / a₀ with hl
    have hQ's : ∀ u, (Q - l • Q₀).k u ≠ 0 → u ≤ 0 := by
      intro u hu
      by_contra hpos
      push Not at hpos
      apply hu
      have e1 : Q.k u = 0 := by by_contra h; exact absurd (hQs u h) (not_le.mpr hpos)
      have e2 : Q₀.k u = 0 := by by_contra h; exact absurd (hQ₀s u h) (not_le.mpr hpos)
      show Q.k u - l * Q₀.k u = 0
      rw [e1, e2, mul_zero, sub_zero]
    have hcon : ⟪expL, profL (Q - l • Q₀)⟫_ℂ = 0 := by
      rw [profL_sub_smul, inner_sub_right, inner_smul_right, hl, div_mul_cancel₀ _ ha₀, sub_self]
    have hA' := hA _ hQ's hcon
    rw [profL_sub_smul, map_sub, map_smul, inner_sub_right, inner_smul_right, sub_eq_zero] at hA'
    -- `⟪k_Q, w − c expL⟫ = conj l · (⟪k_{Q₀}, w⟫ − c conj a₀) = 0`
    have hE : ⟪profL Q, expL⟫_ℂ = conj l * conj a₀ := by
      rw [← inner_conj_symm, ← map_mul, hl, div_mul_cancel₀ _ ha₀]
    rw [inner_sub_right, inner_smul_right, hpair, hA', map_mul, ← hpair, hE]
    field_simp
    ring

/-- **From test profiles to all of the constrained incoming space**: under the hypothesis of `exists_sub_mem_orth_of`,
`⟪f₀, scat g⟫ = 0` for every `g ∈ DmL2` with `⟪expL, g⟫ = 0`. -/
theorem inner_scat_eq_zero_of (f₀ : L2R)
    (hA : ∀ Q : Profile, (∀ u, Q.k u ≠ 0 → u ≤ 0) → ⟪expL, profL Q⟫_ℂ = 0 → ⟪f₀, scat (profL Q)⟫_ℂ = 0)
    {g : L2R} (hg : g ∈ DmL2) (h0 : ⟪expL, g⟫_ℂ = 0) : ⟪f₀, scat g⟫_ℂ = 0 := by
  rw [inner_symm_scat]
  obtain ⟨c, hcw⟩ := exists_sub_mem_orth_of f₀ hA
  have h2 := Submodule.inner_left_of_mem_orthogonal hg hcw
  rw [inner_sub_left, inner_smul_left, h0, mul_zero, sub_zero] at h2
  exact h2

/-- **Step B**: for a test function `ψ` supported in `(0, ∞)`, `scat⁻¹ k_ψ − c · expL` vanishes on `(−∞, 0)` for some `c`. -/
theorem exists_sub_mem_orth {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hU : tsupport ψ ⊆ Ioi 0) :
    ∃ c : ℂ, scat.symm (profL (ofRealProfile ψ hψ hc)) - c • expL ∈ DmL2ᗮ := by
  obtain ⟨ε, hε, hεψ⟩ := exists_pos_supp hc hU
  have hP : ∀ u, (ofRealProfile ψ hψ hc).k u ≠ 0 → ε ≤ u := ofReal_supp_ge hψ hc hεψ
  exact exists_sub_mem_orth_of _ fun Q hQ h0 =>
    inner_scat_test hε hP hQ (by rw [← inner_expL_profL hQ]; exact h0)

/-! ## 4. Step C and `scat_orth` -/

/-- **Step C**: `g ∈ DmL2` with `⟪expL, g⟫ = 0` has `scat g ∈ DmL2`. -/
theorem scat_mem_DmL2 {g : L2R} (hg : g ∈ DmL2) (h0 : ⟪expL, g⟫_ℂ = 0) : scat g ∈ DmL2 := by
  rw [mem_DmL2]
  have h := (isOpen_Ioi : IsOpen (Ioi (0 : ℝ))).ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (volume : Measure ℝ))
    (f := (scat g : ℝ → ℂ)) (((Lp.memLp (scat g)).locallyIntegrable (by norm_num)).locallyIntegrableOn _) ?_
  · filter_upwards [h] with x hx hpos
    exact hx hpos
  · intro ψ hψ hc hU
    rw [← inner_profL_ofReal ψ hψ hc, inner_symm_scat]
    obtain ⟨c, hcw⟩ := exists_sub_mem_orth hψ hc hU
    have h2 := Submodule.inner_left_of_mem_orthogonal hg hcw
    rw [inner_sub_left, inner_smul_left, h0, mul_zero, sub_zero] at h2
    exact h2

/-- **`scat_orth`: the outgoing and incoming spaces are orthogonal in the translation representation.** For `f` supported in
`[0, ∞)` and `g` supported in `(−∞, 0]` with `∫_{u<0} e^{u/2} g(u) du = 0`: `⟪f, scat g⟫ = 0`. -/
theorem scat_orth {f g : L2R} (hf : f ∈ DmL2ᗮ) (hg : g ∈ DmL2) (h0 : ⟪expL, g⟫_ℂ = 0) : ⟪f, scat g⟫_ℂ = 0 :=
  Submodule.inner_left_of_mem_orthogonal (scat_mem_DmL2 hg h0) hf

/-- The same, in the brief's form with `inner ℂ`. -/
theorem scat_orth' {f g : L2R} (hf : f ∈ DmL2ᗮ) (hg : g ∈ DmL2) (h0 : inner ℂ expL g = 0) :
    inner ℂ f (scat g) = 0 :=
  scat_orth hf hg h0

/-- **`D₊ ⊥ D₋`** on the spectral energy space: `outRep x ∈ L²[0, ∞)`, `inRep y ∈ L²(−∞, 0] ∩ expLᗮ` ⟹ `⟪x, y⟫ = 0`. -/
theorem Dp_orth_Dm {x y : En} (hx : outRep x ∈ DmL2ᗮ) (hy : inRep y ∈ DmL2) (h0 : ⟪expL, inRep y⟫_ℂ = 0) :
    ⟪x, y⟫_ℂ = 0 := by
  have h := scat_orth hx hy h0
  rwa [← TrackF2.outRep_eq_scat, LinearIsometryEquiv.inner_map_map] at h

/-! ## 5. The hypotheses are satisfiable by nonzero vectors -/

/-- `transl 1 expL − e^{−1/2} expL` vanishes on `(−∞, 0)`. -/
theorem shift_expL_one : transl 1 expL - ((Real.exp (-(1 / 2)) : ℝ) : ℂ) • expL ∈ DmL2ᗮ := by
  rw [mem_DmL2_orth_iff]
  filter_upwards [Lp.coeFn_sub (transl 1 expL) (((Real.exp (-(1 / 2)) : ℝ) : ℂ) • expL),
    TrackB.coeFn_transl 1 expL, TrackB.ae_eq_comp_sub 1 coeFn_expL,
    Lp.coeFn_smul (((Real.exp (-(1 / 2)) : ℝ) : ℂ)) expL, coeFn_expL] with u hs h1 h2 hsm he hu
  rw [hs, Pi.sub_apply, h1, h2, hsm, Pi.smul_apply, he, expFun_of_neg (by linarith), expFun_of_neg hu, smul_eq_mul,
    ← Complex.ofReal_mul, ← Real.exp_add, sub_eq_zero]
  congr 2
  ring

theorem inner_expL_transl_neg_one : ⟪expL, transl (-1) expL⟫_ℂ = ((Real.exp (-(1 / 2)) : ℝ) : ℂ) * ⟪expL, expL⟫_ℂ := by
  have e1 : ⟪expL, transl (-1) expL⟫_ℂ = ⟪transl 1 expL, expL⟫_ℂ := by
    rw [← LinearIsometryEquiv.inner_map_map (transl 1) expL (transl (-1) expL), ← TrackB.transl_add, add_neg_cancel,
      TrackB.transl_zero]
  have h0 := Submodule.inner_left_of_mem_orthogonal expL_mem_DmL2 shift_expL_one
  rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, sub_eq_zero] at h0
  rw [e1, h0]

/-- **Non-triviality**: nonzero `f ∈ DmL2ᗮ` and nonzero `g ∈ DmL2` with `⟪expL, g⟫ = 0` exist. -/
theorem exists_nontrivial : ∃ f g : L2R, f ≠ 0 ∧ g ≠ 0 ∧ f ∈ DmL2ᗮ ∧ g ∈ DmL2 ∧ ⟪expL, g⟫_ℂ = 0 := by
  have hμ : ((-1 : ℂ)).re < 0 := by norm_num
  set c : ℂ := ((Real.exp (-(1 / 2)) : ℝ) : ℂ) with hc
  refine ⟨TrackB.expL2 (-1) hμ, transl (-1) expL - c • expL, TrackB.expL2_ne_zero hμ, ?_,
    TrackB.expL2_mem_orth hμ, ?_, ?_⟩
  · intro h
    rw [sub_eq_zero] at h
    have hn := congrArg norm h
    rw [LinearIsometryEquiv.norm_map, norm_smul, hc, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at hn
    have hne : ‖expL‖ ≠ 0 := norm_ne_zero_iff.mpr expL_ne_zero
    have h1 : Real.exp (-(1 / 2)) = 1 := by
      have := mul_right_cancel₀ hne (hn.symm.trans (one_mul _).symm)
      exact this
    have h2 : Real.exp (-(1 / 2)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  · exact DmL2.sub_mem (TrackB.transl_mem_DmL2 (by norm_num) expL_mem_DmL2) (DmL2.smul_mem c expL_mem_DmL2)
  · rw [inner_sub_right, inner_smul_right, inner_expL_transl_neg_one, sub_self]

end RH.WaveSystem.TrackG1
