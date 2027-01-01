import Vendor.Whole.Jan01.OnTheWall.OneTime
import Vendor.Whole.Dec31.UnfoldedOnly.Tested

/-!
# What the states follow on a wall obeys the wave equation along the wall, tested

Thirteenth file on universes that lie on a wall.

* `ibp_err`: two functions of the time, each almost the derivative of the other, tested.
* **`weak_wave`**: unit states of bounded energy on `⌈ħ^(−1/49)⌉` points whose smeared fields tend to those of a universe that lies on the line `Re = c` along an arc: `s = log|z − c|` obeys `∫ φ'' ∮ h s = ∫ φ e^{−2t} ∮ h'' s`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.OnTheWall

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow RH.GravityLaw.UnfoldedOnly
open RH.GravityLaw.EinsteinLimit (dens₀ ptsN tendsto_ptsN ptsN_facts obsO)
open RH.GravityLaw.RootIILimit (test_bound)

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff

/-- **Two functions of the time, each almost the derivative of the other, tested.** -/
theorem ibp_err {σ τ : ℝ} (hστ : σ < τ) {m g M er : ℝ → ℝ} (hd : ∀ t ∈ Icc σ τ, ∃ m' g' : ℝ, HasDerivAt m m' t ∧ HasDerivAt g g' t ∧ |m' - M t| ≤ er t ∧ |g' - m t| ≤ er t) (cM : ContinuousOn M (Icc σ τ)) (cer : ContinuousOn er (Icc σ τ))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Ioo σ τ) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ t ∈ Icc σ τ, |φ t| ≤ A ∧ |deriv φ t| ≤ A) :
    |(∫ t in σ..τ, deriv (deriv φ) t * g t) - ∫ t in σ..τ, φ t * M t| ≤ 2 * A * ∫ t in σ..τ, er t := by
  have dφ : ∀ t, HasDerivAt φ (deriv φ t) t := fun t => (hφ.differentiable (by simp) t).hasDerivAt
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.1 hφ).2
  have dφ' : ∀ t, HasDerivAt (deriv φ) (deriv (deriv φ) t) t := fun t => (hφ'.differentiable (by simp) t).hasDerivAt
  have cφ'' : Continuous (deriv (deriv φ)) := (contDiff_infty_iff_deriv.1 hφ').2.continuous
  have end0 : ∀ t ∉ Ioo σ τ, φ t = 0 ∧ deriv φ t = 0 := fun t ht => by
    have hn : t ∉ tsupport φ := fun h => ht (hφs h)
    refine ⟨image_eq_zero_of_notMem_tsupport hn, ?_⟩
    have : φ =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hn] with x hx using image_eq_zero_of_notMem_tsupport hx
    rw [this.deriv_eq]; simp
  have hu : uIcc σ τ = Icc σ τ := uIcc_of_le hστ.le
  have cg : ContinuousOn g (Icc σ τ) := fun t ht => by obtain ⟨m', g', -, h, -⟩ := hd t ht; exact h.continuousAt.continuousWithinAt
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = fun t => deriv (deriv φ) t * g t - φ t * M t := ⟨_, rfl⟩
  have ck : ContinuousOn k (Icc σ τ) := hk ▸ (cφ''.continuousOn.mul cg).sub (hφ.continuous.continuousOn.mul cM)
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℝ → ℝ, k₁ = IccExtend hστ.le ((Icc σ τ).restrict k) := ⟨_, rfl⟩
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ → ℝ, r₁ = IccExtend hστ.le ((Icc σ τ).restrict er) := ⟨_, rfl⟩
  have ck₁ : Continuous k₁ := hk₁ ▸ (continuousOn_iff_continuous_restrict.1 ck).Icc_extend'
  have cr₁ : Continuous r₁ := hr₁ ▸ (continuousOn_iff_continuous_restrict.1 cer).Icc_extend'
  have ek : ∀ t ∈ Icc σ τ, k₁ t = k t := fun t ht => by rw [hk₁, IccExtend_of_mem hστ.le _ ht]; rfl
  have er' : ∀ t ∈ Icc σ τ, r₁ t = er t := fun t ht => by rw [hr₁, IccExtend_of_mem hστ.le _ ht]; rfl
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun t => deriv φ t * g t - φ t * m t - ∫ s in σ..t, k₁ s := ⟨_, rfl⟩
  have key : ∀ t ∈ Icc σ τ, ∃ P' : ℝ, HasDerivWithinAt P P' (Icc σ τ) t ∧ ‖P'‖ ≤ 2 * A * r₁ t := fun t ht => by
    obtain ⟨m', g', a1, a2, a3, a4⟩ := hd t ht
    have a6 : HasDerivAt (fun t => ∫ s in σ..t, k₁ s) (k₁ t) t := (ck₁.integral_hasStrictDerivAt σ t).hasDerivAt
    have a7 : HasDerivAt P (deriv (deriv φ) t * g t + deriv φ t * g' - (deriv φ t * m t + φ t * m') - k₁ t) t := by
      rw [hP]; exact (((dφ' t).mul a2).sub ((dφ t).mul a1)).sub a6
    refine ⟨_, a7.hasDerivWithinAt, ?_⟩
    obtain ⟨b1, b2⟩ := hA t ht
    rw [ek t ht, hk, er' t ht]
    have e1 : deriv (deriv φ) t * g t + deriv φ t * g' - (deriv φ t * m t + φ t * m') - (deriv (deriv φ) t * g t - φ t * M t) = deriv φ t * (g' - m t) - φ t * (m' - M t) := by ring
    rw [e1, Real.norm_eq_abs]
    have c1 := mul_le_mul b2 a4 (abs_nonneg _) hA0
    have c2 := mul_le_mul b1 a3 (abs_nonneg _) hA0
    rw [← abs_mul] at c1 c2
    exact (abs_sub _ _).trans (by linarith)
  choose! P' hP1 hP2 using key
  obtain ⟨B₃, hB₃⟩ : ∃ B : ℝ → ℝ, B = fun t => 2 * A * ∫ s in σ..t, r₁ s := ⟨_, rfl⟩
  have dB : ∀ t, HasDerivAt B₃ (2 * A * r₁ t) t := fun t => hB₃ ▸ (cr₁.integral_hasStrictDerivAt σ t).hasDerivAt.const_mul _
  have hfin := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := P) (f' := P') (a := σ) (b := τ) (fun t ht => (hP1 t ht).continuousWithinAt)
    (fun t ht => (hP1 t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)) (B := B₃) (B' := fun t => 2 * A * r₁ t)
    (by rw [hP, hB₃]; simp [(end0 σ (fun h => lt_irrefl _ h.1)).1, (end0 σ (fun h => lt_irrefl _ h.1)).2]) (fun t _ => (dB t).continuousAt.continuousWithinAt) (fun t _ => (dB t).hasDerivWithinAt)
    (fun t ht => hP2 t ⟨ht.1, ht.2.le⟩) (right_mem_Icc.2 hστ.le)
  have e2 : P τ = -∫ s in σ..τ, k₁ s := by rw [hP]; simp [(end0 τ (fun h => lt_irrefl _ h.2)).1, (end0 τ (fun h => lt_irrefl _ h.2)).2]
  have e3 : ∫ s in σ..τ, k₁ s = ∫ s in σ..τ, k s := intervalIntegral.integral_congr fun t ht => ek t (hu ▸ ht)
  have e4 : ∫ s in σ..τ, r₁ s = ∫ s in σ..τ, er s := intervalIntegral.integral_congr fun t ht => er' t (hu ▸ ht)
  rw [e2, norm_neg, e3, hB₃] at hfin
  simp only [e4] at hfin
  have i1 : IntervalIntegrable (fun t => deriv (deriv φ) t * g t) volume σ τ := ContinuousOn.intervalIntegrable (hu ▸ cφ''.continuousOn.mul cg)
  have i2 : IntervalIntegrable (fun t => φ t * M t) volume σ τ := ContinuousOn.intervalIntegrable (hu ▸ hφ.continuous.continuousOn.mul cM)
  rw [hk, intervalIntegral.integral_sub i1 i2, Real.norm_eq_abs] at hfin
  exact hfin

/-- The neighbours of the points where the test function lives are on the arc. -/
theorem arc_mem {L A₀ A₁ B₀ B₁ : ℝ} (hL : 0 < L) (hA : Arc L A₀ A₁ B₀ B₁) {h : Test L} (hh : ∀ y ∈ Icc 0 L, y ∉ Icc B₀ B₁ → h.1 y = 0) : ∃ n₀ : ℕ, ∀ n ≥ n₀, (∃ j₀ : Fin (n + 1), j₀ ∈ arcJ L n A₀ A₁) ∧
    ∀ i : Fin (n + 1), (h.1 (pls L n i) ≠ 0 ∨ h.1 (pls L n (finRotate (n + 1) i)) ≠ 0) → i ∈ arcJ L n A₀ A₁ ∧ finRotate (n + 1) i ∈ arcJ L n A₀ A₁ := by
  have hAA : A₀ < A₁ := hA.b.trans_le (hA.c.trans hA.d.le)
  obtain ⟨d, hd, d1, d2, d3, d4⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ B₀ - A₀ ∧ d ≤ A₁ - B₁ ∧ d ≤ L - A₁ ∧ d ≤ A₁ - A₀ :=
    ⟨min (B₀ - A₀) (min (A₁ - B₁) (min (L - A₁) (A₁ - A₀))), lt_min (by linarith [hA.b]) (lt_min (by linarith [hA.d]) (lt_min (by linarith [hA.e]) (by linarith))), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (L / d)
  refine ⟨n₂, fun n hn => ?_⟩
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨a, ha⟩ : ∃ a, a = L / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have h1 : a < d := by
    have h0 : (n₂ : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : L / d < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hd] at h2
    rw [ha, div_lt_iff₀ hm]; linarith
  have hnL : ((n : ℝ) + 1) * a = L := by rw [ha]; field_simp
  constructor
  · have h3 := Nat.le_ceil (A₀ / a)
    have h4 := Nat.ceil_lt_add_one (show 0 ≤ A₀ / a by have := hA.a; positivity)
    rw [div_le_iff₀ ha0] at h3
    have h5 : (⌈A₀ / a⌉₊ : ℝ) * a < A₀ + a := by
      have := mul_lt_mul_of_pos_right h4 ha0
      rwa [add_mul, div_mul_cancel₀ _ ha0.ne', one_mul] at this
    have h6 : ⌈A₀ / a⌉₊ < n + 1 := by
      have h7 : (⌈A₀ / a⌉₊ : ℝ) * a < ((n + 1 : ℕ) : ℝ) * a := by
        have : ((n + 1 : ℕ) : ℝ) * a = L := by push_cast; exact hnL
        rw [this]; linarith [hA.e]
      exact_mod_cast lt_of_mul_lt_mul_right h7 ha0.le
    exact ⟨⟨⌈A₀ / a⌉₊, h6⟩, mem_arcJ.2 ⟨by rw [← ha]; exact h3, by rw [← ha]; show (⌈A₀ / a⌉₊ : ℝ) * a ≤ A₁; linarith⟩⟩
  · intro i hi
    have inB : ∀ j : Fin (n + 1), h.1 (pls L n j) ≠ 0 → pls L n j ∈ Icc B₀ B₁ := fun j hj => by by_contra h1; exact hj (hh _ (pls_mem hL j) h1)
    have step : i ≠ Fin.last n → pls L n (finRotate (n + 1) i) = pls L n i + a := fun h => by rw [pls, pls, coe_finRotate_of_ne_last h, ← ha]; push_cast; ring
    have pl : pls L n (Fin.last n) = L - a := by rw [pls, Fin.val_last, ← ha]; linarith
    have ne : i ≠ Fin.last n := fun e => by
      rcases hi with h2 | h2
      · have := (inB _ h2).2; rw [e, pl] at this; linarith [hA.d]
      · have h3 := (inB _ h2).1
        rw [e, finRotate_last, pls] at h3
        simp at h3; linarith [hA.a, hA.b]
    have s := step ne
    have k : pls L n i ∈ Icc A₀ (A₁ - a) := by
      rcases hi with h2 | h2
      · have h3 := inB _ h2; exact ⟨by linarith [h3.1, hA.b], by linarith [h3.2]⟩
      · have h3 := inB _ h2; rw [s] at h3; exact ⟨by linarith [h3.1], by linarith [h3.2, hA.d]⟩
    refine ⟨mem_arcJ.2 ⟨k.1, ?_⟩, mem_arcJ.2 ?_⟩
    · have := k.2; show pls L n i ≤ A₁; linarith
    · show pls L n _ ∈ _; rw [s]; exact ⟨by linarith [k.1], by linarith [k.2]⟩

variable {L : ℝ} {c : ℝ} {σ : W} {D : Set ℍ} {χ χ₂ η : ℂ → ℝ} {K K₂ K₃ K' : Set ℍ} {s₀ C : ℝ} {U₁ U₃ : Set ℂ}

/-- A cut-off inside a smaller region. -/
theorem exists_small (w : Wl c σ D) {O : Set ℍ} (hO : IsOpen O) {K₀ : Set ℍ} (hK : IsCompact K₀) (hD : K₀ ⊆ D) (hKO : K₀ ⊆ O) (hσ : ∀ z ∈ K₀, σ • z ∈ O) : ∃ b Kb Ub, CutW σ D b Kb Ub ∧ UpperHalfPlane.coe '' K₀ ⊆ Ub ∧ Kb ⊆ O := by
  have hss : ∀ z : ℍ, σ • σ • z = z := fun z => UpperHalfPlane.ext (by rw [w.refl, w.refl]; exact Complex.ext (by simp) (by simp))
  have w' : Wl c σ (D ∩ (O ∩ (fun z => σ • z) ⁻¹' O)) := by
    obtain ⟨Kd, h1, h2⟩ := w.cpt
    refine ⟨w.op.inter (hO.inter (hO.preimage (continuous_const_smul σ))), ⟨Kd, h1, fun z hz => h2 hz.1⟩, w.refl, fun z hz => ⟨w.stab z hz.1, hz.2.2, ?_⟩, fun g z hz hg => w.only g z hz.1 hg.1⟩
    show σ • σ • z ∈ O
    rw [hss]; exact hz.2.1
  obtain ⟨b, Kb, Ub, h1, h2⟩ := exists_cut w' hK fun z hz => ⟨hD hz, hKO hz, hσ z hz⟩
  exact ⟨b, Kb, Ub, ⟨⟨h1.site.smooth, h1.site.cpt, fun z hz => (h1.site.sub hz).1, h1.site.off, h1.site.even⟩, h1.nonneg, h1.le_one, h1.op, h1.one, h1.supp⟩, h2, fun z hz => (h1.site.sub hz).2.1⟩

/-- The mean of the observable in a state. -/
def gY (h : ℝ → ℝ) {n : ℕ} {Bf : ℝ} (hk : ∀ j : Fin (n + 1), Inv (fun z : Cf n => fO c D η (z j)) Bf) (L : ℝ) (y : HU n) : ℝ := L / ((n : ℝ) + 1) * ∑ j, h (pls L n j) * (⟪y, bmul (hk j).fn Bf (hk j).fn_le y⟫_ℂ).re

theorem gY_cont (h : ℝ → ℝ) {n : ℕ} {Bf : ℝ} (hk : ∀ j : Fin (n + 1), Inv (fun z : Cf n => fO c D η (z j)) Bf) : Continuous (gY h hk L) := by
  unfold gY
  exact continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_const.mul (Complex.continuous_re.comp (continuous_id.inner (bmul (hk j).fn Bf (hk j).fn_le).continuous)))

theorem gY_smul (h : ℝ → ℝ) {n : ℕ} {Bf : ℝ} (hk : ∀ j : Fin (n + 1), Inv (fun z : Cf n => fO c D η (z j)) Bf) {a : ℂ} (ha : ‖a‖ = 1) (y : HU n) : gY h hk L (a • y) = gY h hk L y := by
  unfold gY
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', ha]; simp

theorem gY_le (hL : 0 < L) {h : ℝ → ℝ} {H : ℝ} (hH0 : 0 ≤ H) (hH : ∀ x, |h x| ≤ H) {n : ℕ} {Bf : ℝ} (hBf : 0 ≤ Bf) (hk : ∀ j : Fin (n + 1), Inv (fun z : Cf n => fO c D η (z j)) Bf) {y : HU n} (hy : ‖y‖ ≤ 1) : |gY h hk L y| ≤ L * H * Bf :=
  sum_pl hL hH0 (fun j => hH _) (fun j _ => by
    have h1 := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) y (bmul (hk j).fn Bf (hk j).fn_le y))
    have h2 : ‖bmul (hk j).fn Bf (hk j).fn_le y‖ ≤ Bf := (norm_bmul_le _ _ _).trans (mul_le_of_le_one_right hBf hy)
    exact h1.trans ((mul_le_mul hy h2 (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))) hBf

/-- The means in two near states are near. -/
theorem gY_sub (hL : 0 < L) {h : ℝ → ℝ} {H : ℝ} (hH0 : 0 ≤ H) (hH : ∀ x, |h x| ≤ H) {n : ℕ} {Bf : ℝ} (hBf : 0 ≤ Bf) (hk : ∀ j : Fin (n + 1), Inv (fun z : Cf n => fO c D η (z j)) Bf) {y v : HU n} (hy : ‖y‖ ≤ 1) (hv : ‖v‖ ≤ 1) {N : ℝ} (hN : ‖y - v‖ ≤ N) :
    |gY h hk L v - gY h hk L y| ≤ L * H * (2 * Bf * N) := by
  have N0 : 0 ≤ N := (norm_nonneg _).trans hN
  have e : gY h hk L v - gY h hk L y = L / ((n : ℝ) + 1) * ∑ j, h (pls L n j) * ((⟪v, bmul (hk j).fn Bf (hk j).fn_le v⟫_ℂ).re - (⟪y, bmul (hk j).fn Bf (hk j).fn_le y⟫_ℂ).re) := by
    unfold gY; rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  refine sum_pl hL hH0 (fun j => hH _) (fun j _ => ?_) (by positivity)
  obtain ⟨T, hT⟩ : ∃ T, T = bmul (hk j).fn Bf (hk j).fn_le := ⟨_, rfl⟩
  have e2 : (⟪v, T v⟫_ℂ).re - (⟪y, T y⟫_ℂ).re = -(⟪y - v, T v⟫_ℂ).re - (⟪y, T (y - v)⟫_ℂ).re := by
    rw [map_sub, inner_sub_left, inner_sub_right, Complex.sub_re, Complex.sub_re]; ring
  have b1 := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (y - v) (T v))
  have b2 := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) y (T (y - v)))
  have n1 : ‖T v‖ ≤ Bf := by rw [hT]; exact (norm_bmul_le _ _ _).trans (mul_le_of_le_one_right hBf hv)
  have n2 : ‖T (y - v)‖ ≤ Bf * N := by rw [hT]; exact (norm_bmul_le _ _ _).trans (mul_le_mul_of_nonneg_left hN hBf)
  rw [← hT, e2]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  have c1 := b1.trans (mul_le_mul hN n1 (norm_nonneg _) N0)
  have c2 := b2.trans (mul_le_mul hy n2 (norm_nonneg _) zero_le_one)
  linarith

variable (S : Sit c σ D χ χ₂ η K K₂ K₃ s₀ C K' U₁ U₃)
include S

set_option maxHeartbeats 3200000 in
/-- **What unit states of bounded energy follow along a wall obeys the wave equation along it, tested.** -/
theorem weak_wave {σ' τ a' b' : ℝ} (hL : 0 < L) (hσ : σ' < τ) (ha' : a' < σ') (hb' : τ < b') {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n} (hV : ∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n))
    {u : ℝ × ℝ → ℍ} (cu : ContinuousOn u (Icc σ' τ ×ˢ univ)) {A₀ A₁ B₀ B₁ : ℝ} (hA : Arc L A₀ A₁ B₀ B₁) {w₀ : ℍ}
    (hp : ∀ t ∈ Icc σ' τ, ∀ θ ∈ Icc A₀ A₁, σ • u (t, θ) = u (t, θ) ∧ u (t, θ) ∈ D ∧ (u (t, θ) : ℂ) ∈ U₁ ∧ (u (t, θ) : ℂ) ∈ U₃ ∧ dist (u (t, θ)) w₀ < 1 / 2)
    {x : ∀ ħ, HU (ptsN ħ)} (hx : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖x ħ‖ = 1)
    {E : ℝ} (hE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc a' b', ∃ q : QU (ptsN ħ) 1, embU (ptsN ħ) 1 q = V ħ (ptsN ħ) t 0 (x ħ) ∧ kap L ħ (ptsN ħ) * en (epl ħ t) q ≤ E)
    (hf : ∀ t ∈ Icc σ' τ, ∀ (v : ℕ) (h : Test L), Tendsto (fun ħ => ⟪V ħ (ptsN ħ) t 0 (x ħ), UnfoldedLattice.phaseU (smear L (fun _ => obsO) (ptsN ħ) v h) (V ħ (ptsN ħ) t 0 (x ħ))⟫_ℂ) (𝓝[>] 0)
      (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (u (t, θ)) : ℝ) : ℂ) * Complex.I))))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Ioo σ' τ) {h : Test L} (hh : ∀ y ∈ Icc 0 L, y ∉ Icc B₀ B₁ → h.1 y = 0) :
    ∫ t in σ'..τ, deriv (deriv φ) t * ∫ θ in (0 : ℝ)..L, h.1 θ * fO c D η (u (t, θ)) =
      ∫ t in σ'..τ, φ t * (Real.exp (-2 * t) * ∫ θ in (0 : ℝ)..L, (Test.D (Test.D h)).1 θ * fO c D η (u (t, θ))) := by
  have hw := S.ct.wl
  have sf := site_lg hw S.cη
  have se := site_rt hw S.cη
  obtain ⟨B, B', hB, hB', invχ⟩ := inv_rt hw S.ct.one
  obtain ⟨Bf, Bl, hBf, hBl, invf⟩ := inv_rt hw sf
  obtain ⟨Be, hBe0, hBe'⟩ := se.bound
  have cr : Continuous (eO c D η) := continuous_rt hw se
  have cfO : Continuous (fO c D η) := continuous_rt hw sf
  have hBe : ∀ z, |eO c D η z| ≤ Be := rt_bd hw se hBe0 hBe'
  choose hj h' using invχ
  have invf : ∀ (N : ℕ) (j : Fin (N + 1)), ∃ h : Inv (fun z : Cf N => fO c D η (z j)) Bf, ∀ i z, ‖h.lp i z‖ ≤ Bl := invf
  choose hk hkl using invf
  have hcc : ∀ (n : ℕ) (j : Fin (n + 1)) b z, ‖fkk cr (hk n) j b z‖ ≤ Be * Bf := fun n j b z => by
    show ‖(eO c D η (z j) : ℂ) * (hk n j).gr j b z‖ ≤ _
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hBe _) ((hk n j).grad j b z) (norm_nonneg _) hBe0
  obtain ⟨H, hH, hh0, hh2, -⟩ := tst hL h
  obtain ⟨E₁, hE₁⟩ : ∃ E₁, E₁ = max E 0 := ⟨_, rfl⟩
  have hE₁0 : 0 ≤ E₁ := hE₁ ▸ le_max_right _ _
  obtain ⟨X₀, hX₀⟩ : ∃ X₀, X₀ = Real.exp (-2 * σ') := ⟨_, rfl⟩
  have hX₀0 : 0 ≤ X₀ := hX₀ ▸ (Real.exp_pos _).le
  have ex : ∀ t ∈ Icc σ' τ, Real.exp (-2 * t) ≤ X₀ := fun t ht => by rw [hX₀]; exact Real.exp_le_exp.2 (by linarith [ht.1])
  obtain ⟨Kc, hKc, one⟩ := one_time S hL h hE₁0 hX₀0 hB' cr hBe hBf (by positivity : 0 ≤ Be * Bf) hB
  obtain ⟨A, hA0, hAφ⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc σ' τ, |φ t| ≤ A ∧ |deriv φ t| ≤ A ∧ |deriv (deriv φ) t| ≤ A := by
    have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.1 hφ).2
    obtain ⟨a, ha⟩ := (isCompact_Icc (a := σ') (b := τ)).exists_bound_of_continuousOn hφ.continuous.continuousOn
    obtain ⟨b, hb⟩ := (isCompact_Icc (a := σ') (b := τ)).exists_bound_of_continuousOn hφ'.continuous.continuousOn
    obtain ⟨d, hd⟩ := (isCompact_Icc (a := σ') (b := τ)).exists_bound_of_continuousOn (contDiff_infty_iff_deriv.1 hφ').2.continuous.continuousOn
    have a0 : σ' ∈ Icc σ' τ := left_mem_Icc.2 hσ.le
    exact ⟨max a (max b d), (norm_nonneg _).trans ((ha σ' a0).trans (le_max_left _ _)), fun t ht => ⟨(ha t ht).trans (le_max_left _ _), (hb t ht).trans ((le_max_left _ _).trans (le_max_right _ _)), (hd t ht).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  have cφ : Continuous φ := hφ.continuous
  have cφ2 : Continuous (deriv (deriv φ)) := (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 hφ).2).2.continuous
  obtain ⟨p1, p2, p3⟩ := ptsN_facts
  have hħ0 : Tendsto (fun ħ : ℝ => ħ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have km : Tendsto (fun ħ => kap L ħ (ptsN ħ) * ((ptsN ħ : ℝ) + 1)) (𝓝[>] 0) (𝓝 0) := by
    have := (p2.mul hħ0).const_mul (1 / (2 * L))
    rw [mul_zero, mul_zero] at this
    refine this.congr fun ħ => ?_
    rw [kap, dens₀]; field_simp
  have hAA : A₀ ≤ A₁ := hA.b.le.trans (hA.c.trans hA.d.le)
  obtain ⟨n₀, arc⟩ := arc_mem hL hA hh
  have jex : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), n₀ ≤ ptsN ħ := tendsto_ptsN.eventually_ge_atTop n₀
  have cut' : ∀ t ∈ Icc σ' τ, Continuous fun θ => u (t, θ) := fun t ht => continuousOn_univ.1 (cu.comp (f := fun θ : ℝ => (t, θ)) (by fun_prop) fun θ _ => ⟨ht, mem_univ _⟩)
  have hu' : uIcc σ' τ = Icc σ' τ := uIcc_of_le hσ.le
  -- the two sides at one value of Planck's constant, in the states, and their limits
  have hnx : ∀ ħ, ‖x ħ‖ = 1 → ∀ t, ‖V ħ (ptsN ħ) t 0 (x ħ)‖ = 1 := fun ħ h t => by rw [LinearIsometryEquiv.norm_map, h]
  have cVt : ∀ ħ, 0 < ħ → Continuous fun t => V ħ (ptsN ħ) t 0 (x ħ) := fun ħ hħ => (hV ħ hħ (ptsN ħ)).continuous 0 (x ħ)
  have hEt : ∀ t ∈ Icc σ' τ, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ q : QU (ptsN ħ) 1, embU (ptsN ħ) 1 q = V ħ (ptsN ħ) t 0 (x ħ) ∧ ((ptsN ħ : ℝ) + 1) * ∑ i, ‖gapC (ptsN ħ) i q‖ ^ 2 ≤ 2 * L * Real.exp (2 * t) * E₁ := fun t ht => by
    filter_upwards [self_mem_nhdsWithin, hE] with ħ hħ h1
    have hħ : 0 < ħ := hħ
    obtain ⟨q, q1, q2⟩ := h1 t ⟨ha'.le.trans ht.1, ht.2.trans hb'.le⟩
    refine ⟨q, q1, ?_⟩
    have h2 : dens₀ L (ptsN ħ) * Real.exp (-2 * t) * ∑ i, ‖gapC (ptsN ħ) i q‖ ^ 2 ≤ E₁ := by
      rw [← kap_epl hħ]
      have h3 : kap L ħ (ptsN ħ) * en (epl ħ t) q = kap L ħ (ptsN ħ) * ∑ i, ∑ b, ‖gradU i b q‖ ^ 2 + kap L ħ (ptsN ħ) * epl ħ t * ∑ i, ‖gapC (ptsN ħ) i q‖ ^ 2 := by rw [en]; ring
      have h4 := mul_nonneg (kap_pos hL hħ (ptsN ħ)).le (grad_nonneg q)
      have h5 : E ≤ E₁ := hE₁ ▸ le_max_left _ _
      linarith
    have h6 : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by rw [← Real.exp_add]; simp
    have h7 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * L * Real.exp (2 * t) by positivity)
    refine le_trans (le_of_eq ?_) h7
    rw [dens₀]
    have h8 : 2 * L * Real.exp (2 * t) * (((ptsN ħ : ℝ) + 1) / (2 * L) * Real.exp (-2 * t) * ∑ i, ‖gapC (ptsN ħ) i q‖ ^ 2) = (Real.exp (2 * t) * Real.exp (-2 * t)) * (((ptsN ħ : ℝ) + 1) * ∑ i, ‖gapC (ptsN ħ) i q‖ ^ 2) := by
      generalize Real.exp (2 * t) = a
      generalize Real.exp (-2 * t) = d
      field_simp
    rw [h8, h6, one_mul]
  have lim : ∀ (k : Test L), ∀ t ∈ Icc σ' τ, Tendsto (fun ħ => gY k.1 (hk (ptsN ħ)) L (V ħ (ptsN ħ) t 0 (x ħ))) (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..L, k.1 θ * fO c D η (u (t, θ)))) := fun k t ht => by
    have m := mean_limit hL (cut' t ht) tendsto_ptsN (y := fun ħ => V ħ (ptsN ħ) t 0 (x ħ)) (by filter_upwards [hx] with ħ hħ using hnx ħ hħ t) (hEt t ht) (hf t ht) cfO (rt_inv hw sf) (rt_bd hw sf sf.bound.choose_spec.1 sf.bound.choose_spec.2) (c := k.1) k.2.1.continuous
    refine m.congr fun ħ => ?_
    unfold gY
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [inner_bmul]
    have e : ∫ z, (hk (ptsN ħ) j).fn z * ((‖V ħ (ptsN ħ) t 0 (x ħ) z‖ ^ 2 : ℝ) : ℂ) ∂muU (ptsN ħ) = ((∫ z, fO c D η (z j) * ‖V ħ (ptsN ħ) t 0 (x ħ) z‖ ^ 2 ∂muU (ptsN ħ) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]; exact integral_congr_ae (ae_of_all _ fun z => (Complex.ofReal_mul _ _).symm)
    exact ((congrArg Complex.re e).trans (Complex.ofReal_re _)).symm
  obtain ⟨Lh, hLh⟩ : ∃ X : ℝ, X = |(∫ t in σ'..τ, deriv (deriv φ) t * ∫ θ in (0 : ℝ)..L, h.1 θ * fO c D η (u (t, θ))) - ∫ t in σ'..τ, φ t * (Real.exp (-2 * t) * ∫ θ in (0 : ℝ)..L, (Test.D (Test.D h)).1 θ * fO c D η (u (t, θ)))| := ⟨_, rfl⟩
  have sub : ∀ t ∈ Set.uIoc σ' τ, t ∈ Icc σ' τ := fun t ht => by rw [uIoc_of_le hσ.le] at ht; exact Ioc_subset_Icc_self ht
  have LS : Tendsto (fun ħ => |(∫ t in σ'..τ, deriv (deriv φ) t * gY h.1 (hk (ptsN ħ)) L (V ħ (ptsN ħ) t 0 (x ħ))) - ∫ t in σ'..τ, φ t * (Real.exp (-2 * t) * gY (Test.D (Test.D h)).1 (hk (ptsN ħ)) L (V ħ (ptsN ħ) t 0 (x ħ)))|) (𝓝[>] 0) (𝓝 Lh) := by
    rw [hLh]
    refine ((Tendsto.sub ?_ ?_).abs)
    · refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => A * (L * H * Bf)) ?_ ?_ intervalIntegrable_const (ae_of_all _ fun t ht => (lim h t (sub t ht)).const_mul _)
      · filter_upwards [self_mem_nhdsWithin] with ħ hħ
        exact (cφ2.mul ((gY_cont _ _).comp (cVt ħ hħ))).aestronglyMeasurable
      · filter_upwards [hx] with ħ hħ
        refine ae_of_all _ fun t ht => ?_
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (hAφ t (sub t ht)).2.2 (gY_le hL hH hh0 hBf _ (hnx ħ hħ t).le) (abs_nonneg _) hA0
    · refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => A * (X₀ * (L * H * Bf))) ?_ ?_ intervalIntegrable_const (ae_of_all _ fun t ht => ((lim (Test.D (Test.D h)) t (sub t ht)).const_mul _).const_mul _)
      · filter_upwards [self_mem_nhdsWithin] with ħ hħ
        exact (cφ.mul ((by fun_prop : Continuous fun t : ℝ => Real.exp (-2 * t)).mul ((gY_cont _ _).comp (cVt ħ hħ)))).aestronglyMeasurable
      · filter_upwards [hx] with ħ hħ
        refine ae_of_all _ fun t ht => ?_
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (hAφ t (sub t ht)).1 (mul_le_mul (ex t (sub t ht)) (gY_le hL hH hh2 hBf _ (hnx ħ hħ t).le) (abs_nonneg _) hX₀0) (by positivity) hA0
  -- the path as a compact set
  obtain ⟨Kp, hKp⟩ : ∃ Kp : Set ℍ, Kp = u '' (Icc σ' τ ×ˢ Icc A₀ A₁) := ⟨_, rfl⟩
  have cKp : IsCompact Kp := by rw [hKp]; exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (cu.mono (prod_mono_right (subset_univ _)))
  have pKp : ∀ z ∈ Kp, σ • z = z ∧ z ∈ D ∧ (z : ℂ) ∈ U₁ ∧ (z : ℂ) ∈ U₃ ∧ dist z w₀ < 1 / 2 := by rw [hKp]; rintro _ ⟨⟨t, θ⟩, ⟨ht, hθ⟩, rfl⟩; exact hp t ht θ hθ
  -- the bound at a given accuracy
  have main : ∀ e₀ μ : ℝ, 0 < e₀ → 1 ≤ μ → Lh ≤ 2 * A * (Kc * ((τ - σ') * (e₀ + √((E₁ + 1) / μ)))) + (τ - σ') * (A * (1 + X₀) * (L * H * (2 * Bf * √((E₁ + 1) / μ)))) := fun e₀ μ he₀ hμ => by
    have hμ0 : 0 < μ := by linarith
    obtain ⟨N, hN⟩ : ∃ N, N = √((E₁ + 1) / μ) := ⟨_, rfl⟩
    have hN0 : 0 ≤ N := hN ▸ Real.sqrt_nonneg _
    rw [← hN]
    -- the sites near the wall
    obtain ⟨Sn, hSn⟩ : ∃ Sn : Set ℍ, Sn = {z | z ∈ D ∧ (z : ℂ) ∈ U₁ ∧ (z : ℂ) ∈ U₃ ∧ nc c z < (1 + e₀) * z.im ^ 2 ∧ dist z w₀ < 1 / 2} := ⟨_, rfl⟩
    have oSn : IsOpen Sn := by
      rw [hSn]
      have cc := UpperHalfPlane.continuous_coe
      have ci := UpperHalfPlane.continuous_im
      exact hw.op.inter ((S.cχ.op.preimage cc).inter ((S.cη.op.preimage cc).inter ((isOpen_lt ((nc_smooth c).continuous.comp cc) (continuous_const.mul (ci.pow 2))).inter (isOpen_lt (continuous_id.dist continuous_const) continuous_const))))
    have inSn : Kp ⊆ Sn := fun z hz => by
      obtain ⟨a1, a2, a3, a4, a5⟩ := pKp z hz
      rw [hSn]
      refine ⟨a2, a3, a4, ?_, a5⟩
      have hre : z.re = c := by
        have := congrArg Complex.re (hw.refl z)
        rw [a1] at this
        have h1 : (z : ℂ).re = z.re := rfl
        simp at this; linarith
      have hy : 0 < z.im ^ 2 := pow_pos z.im_pos 2
      rw [nc, show (z : ℂ).re = z.re from rfl, show (z : ℂ).im = z.im from rfl, hre, sub_self]; nlinarith
    obtain ⟨b, Kb, Ub, hb, hKU, hKb⟩ := exists_small hw oSn cKp (fun z hz => (pKp z hz).2.1) inSn fun z hz => by rw [(pKp z hz).1]; exact inSn hz
    obtain ⟨ρ, hρ, hρ1⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ Kp, ∀ v : ℍ, dist v z ≤ 2 * ρ → v ∈ D ∧ (v : ℂ) ∈ Ub := by
      obtain ⟨δ, hδ, hs⟩ := cKp.exists_cthickening_subset_open (hw.op.inter (hb.op.preimage UpperHalfPlane.continuous_coe)) fun z hz => ⟨(pKp z hz).2.1, hKU ⟨z, hz, rfl⟩⟩
      exact ⟨δ / 2, by positivity, fun z hz v hv => hs (Metric.mem_cthickening_of_dist_le v z δ _ hz (by linarith))⟩
    obtain ⟨G, hG0, hfar⟩ := far_fw hw hb
    have arc' := fun (n : ℕ) (hn : n₀ ≤ n) => (arc n hn).1
    choose! j₀ hj₀ using arc'
    obtain ⟨e, he⟩ : ∃ e : ℝ → ℝ → ℝ, e = fun ħ t => ∫ z, fw D b (arcJ L (ptsN ħ) A₀ A₁) (j₀ (ptsN ħ)) z ^ 2 * ‖V ħ (ptsN ħ) t 0 (x ħ) z‖ ^ 2 ∂muU (ptsN ħ) := ⟨_, rfl⟩
    have e0 : ∀ ħ t, 0 ≤ e ħ t := fun ħ t => by rw [he]; exact integral_nonneg fun z => by positivity
    have ecut : ∀ ħ, ∀ hn : n₀ ≤ ptsN ħ, ∀ y : HU (ptsN ħ), ‖(hfar (ptsN ħ) (arcJ L (ptsN ħ) A₀ A₁) _ (hj₀ _ hn)).1.cut y‖ ^ 2 = ∫ z, fw D b (arcJ L (ptsN ħ) A₀ A₁) (j₀ (ptsN ħ)) z ^ 2 * ‖y z‖ ^ 2 ∂muU (ptsN ħ) := fun ħ hn y => by
      rw [norm_sq_ae (EventuallyEq.refl _ _)]
      refine integral_congr_ae (((hfar (ptsN ħ) (arcJ L (ptsN ħ) A₀ A₁) _ (hj₀ _ hn)).1.cut_ae y).mono fun z hz => ?_)
      simp only [hz, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    have hec : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), Continuous (e ħ) := by
      filter_upwards [self_mem_nhdsWithin, jex] with ħ hħ hn
      have : e ħ = fun t => ‖(hfar (ptsN ħ) (arcJ L (ptsN ħ) A₀ A₁) _ (hj₀ _ hn)).1.cut (V ħ (ptsN ħ) t 0 (x ħ))‖ ^ 2 := funext fun t => by rw [he, ecut ħ hn]
      rw [this]
      exact (((hfar (ptsN ħ) (arcJ L (ptsN ħ) A₀ A₁) _ (hj₀ _ hn)).1.cut.continuous.comp (cVt ħ hħ)).norm).pow 2
    have e1 : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, e ħ t ≤ 1 := by
      filter_upwards [hx, jex] with ħ hħ hn t
      have h1 := ecut ħ hn (V ħ (ptsN ħ) t 0 (x ħ))
      have h2 : ‖(hfar (ptsN ħ) (arcJ L (ptsN ħ) A₀ A₁) _ (hj₀ _ hn)).1.cut (V ħ (ptsN ħ) t 0 (x ħ))‖ ≤ 1 := (norm_bmul_le _ _ _).trans (by rw [one_mul, hnx ħ hħ])
      rw [he]; simp only; rw [← h1]
      exact pow_le_one₀ (norm_nonneg _) h2
    have elim : ∀ t ∈ Icc σ' τ, Tendsto (fun ħ => e ħ t) (𝓝[>] 0) (𝓝 0) := fun t ht => by
      have key := concW hw hL (cut' t ht) hA.a hA.e (fun θ hθ => (hp t ht θ hθ).1) tendsto_ptsN (y := fun ħ => V ħ (ptsN ħ) t 0 (x ħ)) (by filter_upwards [hx] with ħ hħ using hnx ħ hħ t) (hEt t ht) (hf t ht) hρ
        (fun θ hθ v hv => (hρ1 _ (by rw [hKp]; exact ⟨(t, θ), ⟨ht, hθ⟩, rfl⟩) v hv).1)
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [key (ε / 2) (by positivity), jex] with ħ h1 hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (e0 ħ t), he]
      obtain ⟨hF, -⟩ := hfar (ptsN ħ) (arcJ L (ptsN ħ) A₀ A₁) _ (hj₀ _ hn)
      refine (h1 _ ((Complex.continuous_re.comp hF.inv.smooth.c1.continuous).congr fun z => Complex.ofReal_re _) hF.nonneg hF.le_one fun z g hz => ?_).trans_lt (by linarith)
      have inb : ∀ j ∈ arcJ L (ptsN ħ) A₀ A₁, g • z j ∈ D ∧ ((g • z j : ℍ) : ℂ) ∈ Ub := fun j hj => hρ1 _ (by rw [hKp]; exact ⟨(t, _), ⟨ht, mem_arcJ.1 hj⟩, rfl⟩) _ (by linarith [hz j hj])
      exact fw_zero hw hb (hj₀ _ hn) (inb _ (hj₀ _ hn)).1 fun j hj => (inb j hj).2
    -- the error and its limit
    obtain ⟨er, her⟩ : ∃ er : ℝ → ℝ → ℝ, er = fun ħ t => erW (ptsN ħ) e₀ N √(farN L ħ (ptsN ħ) μ G (e ħ t)) := ⟨_, rfl⟩
    have RS : Tendsto (fun ħ => 2 * A * (Kc * ∫ t in σ'..τ, er ħ t) + (τ - σ') * (A * (1 + X₀) * (L * H * (2 * Bf * N)))) (𝓝[>] 0) (𝓝 (2 * A * (Kc * ((τ - σ') * (e₀ + N))) + (τ - σ') * (A * (1 + X₀) * (L * H * (2 * Bf * N))))) := by
      refine (((Tendsto.const_mul Kc ?_).const_mul (2 * A)).add_const _)
      have e5 : (τ - σ') * (e₀ + N) = ∫ _ in σ'..τ, (e₀ + N) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [e5]
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 * μ + (1 + 12 * G ^ 2) := ⟨_, rfl⟩
      have farc : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, 0 ≤ farN L ħ (ptsN ħ) μ G (e ħ t) ∧ farN L ħ (ptsN ħ) μ G (e ħ t) ≤ Z := by
        filter_upwards [e1, km.eventually (gt_mem_nhds one_pos), self_mem_nhdsWithin] with ħ h1 h2 h3 t
        have k0 : 0 ≤ kap L ħ (ptsN ħ) * ((ptsN ħ : ℝ) + 1) := mul_nonneg (kap_pos hL h3 _).le (by positivity)
        have := e0 ħ t
        refine ⟨by unfold farN; positivity, ?_⟩
        rw [farN, hZ]
        have a1 := mul_le_mul_of_nonneg_left (h1 t) (show 0 ≤ 2 * μ by positivity)
        have a2 := mul_le_mul_of_nonneg_left h2.le (show 0 ≤ 1 + 12 * G ^ 2 by positivity)
        linarith
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => e₀ + 1 + N + √Z + √Z ^ 2) ?_ ?_ intervalIntegrable_const (ae_of_all _ fun t ht => ?_)
      · filter_upwards [hec] with ħ h1
        have cF : Continuous fun t => √(farN L ħ (ptsN ħ) μ G (e ħ t)) := Real.continuous_sqrt.comp ((continuous_const.mul h1).add continuous_const)
        have : Continuous (er ħ) := by rw [her]; exact (continuous_const.add cF).add (cF.pow 2)
        exact this.aestronglyMeasurable
      · filter_upwards [farc] with ħ h1
        refine ae_of_all _ fun t _ => ?_
        have h2 := Real.sqrt_le_sqrt (h1 t).2
        have h3 := Real.sqrt_nonneg (farN L ħ (ptsN ħ) μ G (e ħ t))
        have h4 : 1 / ((ptsN ħ : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) (ptsN ħ)])
        have h5 : 0 ≤ 1 / ((ptsN ħ : ℝ) + 1) := by positivity
        have h6 := pow_le_pow_left₀ h3 h2 2
        rw [her]; simp only [erW]
        rw [Real.norm_of_nonneg (by positivity)]
        linarith
      · have t1 : Tendsto (fun ħ => farN L ħ (ptsN ħ) μ G (e ħ t)) (𝓝[>] 0) (𝓝 0) := by
          have := ((elim t (sub t ht)).const_mul (2 * μ)).add (km.const_mul (1 + 12 * G ^ 2))
          rw [mul_zero, mul_zero, add_zero] at this
          exact this
        have t2 := (Real.continuous_sqrt.tendsto 0).comp t1
        rw [Real.sqrt_zero] at t2
        have t3 := (((p1.const_add e₀).add_const N).add t2).add (t2.pow 2)
        rw [her]
        simpa [erW] using t3
    refine le_of_tendsto_of_tendsto LS RS ?_
    filter_upwards [self_mem_nhdsWithin, hx, hE, jex, p3, hec, km.eventually (gt_mem_nhds one_pos)] with ħ hħ hx1 hE1 hn hn1 hec hkm
    have hħ : 0 < ħ := hħ
    obtain ⟨n, hnn⟩ : ∃ n, n = ptsN ħ := ⟨_, rfl⟩
    obtain ⟨q, cph, hq, hc1, hq2⟩ := sol_of_flow hL hħ (hV ħ hħ (ptsN ħ)) hx1 (a := a') (b := b') (E := E₁) fun t ht => by
      obtain ⟨q, q1, q2⟩ := hE1 t ht; exact ⟨q, q1, q2.trans (hE₁ ▸ le_max_left _ _)⟩
    have hI : ∀ t ∈ Icc σ' τ, t ∈ Ioo a' b' := fun t ht => ⟨ha'.trans_le ht.1, ht.2.trans_lt hb'⟩
    have hκ : kap L ħ (ptsN ħ) ≤ 1 := le_trans (le_mul_of_one_le_right (kap_pos hL hħ _).le (by linarith [Nat.cast_nonneg (α := ℝ) (ptsN ħ)])) hkm.le
    obtain ⟨hF, hFG⟩ := hfar (ptsN ħ) (arcJ L (ptsN ħ) A₀ A₁) _ (hj₀ _ hn)
    have qn : ∀ t ∈ Icc σ' τ, ‖embU (ptsN ħ) 1 (q t)‖ = 1 := fun t ht => by rw [(hq2 t (Ioo_subset_Icc_self (hI t ht))).1, norm_smul, hc1, one_mul, hnx ħ hx1]
    have ht1 : ∀ t ∈ Icc σ' τ, ∃ m' g' : ℝ, HasDerivAt (fun s => mT h.1 (hj (ptsN ħ)) (hk (ptsN ħ)) cr (hcc (ptsN ħ)) L ħ (uS hL hħ μ q s)) m' t ∧ HasDerivAt (fun s => gT h.1 (hk (ptsN ħ)) L (uS hL hħ μ q s)) g' t ∧
        |m' - Real.exp (-2 * t) * gT (Test.D (Test.D h)).1 (hk (ptsN ħ)) L (uS hL hħ μ q t)| ≤ Kc * er ħ t ∧ |g' - mT h.1 (hj (ptsN ħ)) (hk (ptsN ħ)) cr (hcc (ptsN ħ)) L ħ (uS hL hħ μ q t)| ≤ Kc * er ħ t := fun t ht => by
      have k := one (hj (ptsN ħ)) (h' (ptsN ħ)) (hk (ptsN ħ)) (hcc (ptsN ħ)) (e₀ := e₀) (G := G) (e := e ħ t) (ϑ := fw D b (arcJ L (ptsN ħ) A₀ A₁) (j₀ (ptsN ħ))) (hϑ := hF) (Sn := Sn) hħ hn1 hκ hμ he₀.le (ex t ht) (hI t ht) hq (qn t ht) (hq2 t (Ioo_subset_Icc_self (hI t ht))).2 hFG
        (by
          rw [(hq2 t (Ioo_subset_Icc_self (hI t ht))).1, map_smul, norm_smul, hc1, one_mul, ecut ħ hn, he])
        (fun z hz => by rw [hSn] at hz; exact ⟨hz.1, hz.2.1, S.cη.one _ hz.2.2.1, hz.2.2.2.1.le⟩)
        (fun p hp q hq => by rw [hSn] at hp hq; have := dist_triangle_right p q w₀; linarith [hp.2.2.2.2, hq.2.2.2.2])
        (fun z hz => by
          obtain ⟨g, hg⟩ := fw_near hw hb hz
          exact ⟨g, fun i hi => ⟨hKb (hg i ((arc _ hn).2 i hi).1), hKb (hg _ ((arc _ hn).2 i hi).2)⟩⟩)
      rw [her, hN]; exact k
    have cgT : ∀ k : ℝ → ℝ, ContinuousOn (fun t => gT k (hk (ptsN ħ)) L (uS hL hħ μ q t)) (Icc σ' τ) := fun k t ht => by
      unfold gT
      exact (continuousAt_const.mul (tendsto_finsetSum _ fun j _ => continuousAt_const.mul (hasDerivAt_ps hL hħ (hk (ptsN ħ) j) hq hμ0 (hI t ht)).continuousAt)).continuousWithinAt
    have cer : ContinuousOn (fun t => Kc * er ħ t) (Icc σ' τ) := by
      have cF : Continuous fun t => √(farN L ħ (ptsN ħ) μ G (e ħ t)) := Real.continuous_sqrt.comp ((continuous_const.mul hec).add continuous_const)
      have : Continuous (er ħ) := by rw [her]; exact (continuous_const.add cF).add (cF.pow 2)
      exact (continuous_const.mul this).continuousOn
    have st := ibp_err hσ ht1 ((by fun_prop : Continuous fun t : ℝ => Real.exp (-2 * t)).continuousOn.mul (cgT _)) cer hφ hφs hA0 fun t ht => ⟨(hAφ t ht).1, (hAφ t ht).2.1⟩
    rw [intervalIntegral.integral_const_mul] at st
    -- from the smoothed states to the states
    have near : ∀ (k : ℝ → ℝ), (∀ x, |k x| ≤ H) → ∀ t ∈ Icc σ' τ, |gT k (hk (ptsN ħ)) L (uS hL hħ μ q t) - gY k (hk (ptsN ħ)) L (V ħ (ptsN ħ) t 0 (x ħ))| ≤ L * H * (2 * Bf * N) := fun k hkb t ht => by
      obtain ⟨q1, q2⟩ := hq2 t (Ioo_subset_Icc_self (hI t ht))
      obtain ⟨b1, -, b3, -⟩ := smU_bounds hL hħ hμ0 t (qn t ht).le q2
      have e6 : gT k (hk (ptsN ħ)) L (uS hL hħ μ q t) = gY k (hk (ptsN ħ)) L (embU (ptsN ħ) 1 (uS hL hħ μ q t)) := rfl
      rw [e6, ← gY_smul k (hk (ptsN ħ)) (hc1 t) (V ħ (ptsN ħ) t 0 (x ħ)), ← q1]
      refine gY_sub hL hH hkb hBf _ (qn t ht).le b1 ?_
      rw [hN]
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hμ0, mul_comm]; exact b3.trans (by linarith)
    have i1 : IntervalIntegrable (fun t => deriv (deriv φ) t * gT h.1 (hk (ptsN ħ)) L (uS hL hħ μ q t)) volume σ' τ := ContinuousOn.intervalIntegrable (hu' ▸ cφ2.continuousOn.mul (cgT _))
    have i2 : IntervalIntegrable (fun t => φ t * (Real.exp (-2 * t) * gT (Test.D (Test.D h)).1 (hk (ptsN ħ)) L (uS hL hħ μ q t))) volume σ' τ := ContinuousOn.intervalIntegrable (hu' ▸ cφ.continuousOn.mul ((by fun_prop : Continuous fun t : ℝ => Real.exp (-2 * t)).continuousOn.mul (cgT _)))
    have i3 : IntervalIntegrable (fun t => deriv (deriv φ) t * gY h.1 (hk (ptsN ħ)) L (V ħ (ptsN ħ) t 0 (x ħ))) volume σ' τ := (cφ2.mul ((gY_cont _ _).comp (cVt ħ hħ))).intervalIntegrable _ _
    have i4 : IntervalIntegrable (fun t => φ t * (Real.exp (-2 * t) * gY (Test.D (Test.D h)).1 (hk (ptsN ħ)) L (V ħ (ptsN ħ) t 0 (x ħ)))) volume σ' τ := (cφ.mul ((by fun_prop : Continuous fun t : ℝ => Real.exp (-2 * t)).mul ((gY_cont _ _).comp (cVt ħ hħ)))).intervalIntegrable _ _
    have diff : |((∫ t in σ'..τ, deriv (deriv φ) t * gY h.1 (hk (ptsN ħ)) L (V ħ (ptsN ħ) t 0 (x ħ))) - ∫ t in σ'..τ, φ t * (Real.exp (-2 * t) * gY (Test.D (Test.D h)).1 (hk (ptsN ħ)) L (V ħ (ptsN ħ) t 0 (x ħ)))) -
        ((∫ t in σ'..τ, deriv (deriv φ) t * gT h.1 (hk (ptsN ħ)) L (uS hL hħ μ q t)) - ∫ t in σ'..τ, φ t * (Real.exp (-2 * t) * gT (Test.D (Test.D h)).1 (hk (ptsN ħ)) L (uS hL hħ μ q t)))| ≤ (τ - σ') * (A * (1 + X₀) * (L * H * (2 * Bf * N))) := by
      rw [← intervalIntegral.integral_sub i3 i4, ← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_sub (i3.sub i4) (i1.sub i2), ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := A * (1 + X₀) * (L * H * (2 * Bf * N))) fun t ht => ?_).trans (by rw [abs_of_pos (sub_pos.2 hσ), mul_comm])
      have ht := sub t ht
      have n1 := near h.1 hh0 t ht
      have n2 := near (Test.D (Test.D h)).1 hh2 t ht
      obtain ⟨a1, -, a3⟩ := hAφ t ht
      have e7 : deriv (deriv φ) t * gY h.1 (hk (ptsN ħ)) L (V ħ (ptsN ħ) t 0 (x ħ)) - φ t * (Real.exp (-2 * t) * gY (Test.D (Test.D h)).1 (hk (ptsN ħ)) L (V ħ (ptsN ħ) t 0 (x ħ))) -
          (deriv (deriv φ) t * gT h.1 (hk (ptsN ħ)) L (uS hL hħ μ q t) - φ t * (Real.exp (-2 * t) * gT (Test.D (Test.D h)).1 (hk (ptsN ħ)) L (uS hL hħ μ q t))) =
          φ t * (Real.exp (-2 * t) * (gT (Test.D (Test.D h)).1 (hk (ptsN ħ)) L (uS hL hħ μ q t) - gY (Test.D (Test.D h)).1 (hk (ptsN ħ)) L (V ħ (ptsN ħ) t 0 (x ħ)))) -
            deriv (deriv φ) t * (gT h.1 (hk (ptsN ħ)) L (uS hL hħ μ q t) - gY h.1 (hk (ptsN ħ)) L (V ħ (ptsN ħ) t 0 (x ħ))) := by ring
      rw [e7, Real.norm_eq_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have f1 := mul_le_mul a1 (mul_le_mul (ex t ht) n2 (abs_nonneg _) hX₀0) (by positivity) hA0
      have f2 := mul_le_mul a3 n1 (abs_nonneg _) hA0
      linarith
    have t1 := abs_add_le (((∫ t in σ'..τ, deriv (deriv φ) t * gY h.1 (hk (ptsN ħ)) L (V ħ (ptsN ħ) t 0 (x ħ))) - ∫ t in σ'..τ, φ t * (Real.exp (-2 * t) * gY (Test.D (Test.D h)).1 (hk (ptsN ħ)) L (V ħ (ptsN ħ) t 0 (x ħ)))) -
        ((∫ t in σ'..τ, deriv (deriv φ) t * gT h.1 (hk (ptsN ħ)) L (uS hL hħ μ q t)) - ∫ t in σ'..τ, φ t * (Real.exp (-2 * t) * gT (Test.D (Test.D h)).1 (hk (ptsN ħ)) L (uS hL hħ μ q t))))
      ((∫ t in σ'..τ, deriv (deriv φ) t * gT h.1 (hk (ptsN ħ)) L (uS hL hħ μ q t)) - ∫ t in σ'..τ, φ t * (Real.exp (-2 * t) * gT (Test.D (Test.D h)).1 (hk (ptsN ħ)) L (uS hL hħ μ q t)))
    rw [sub_add_cancel] at t1
    linarith
  -- the accuracy to zero
  have L0 : Lh ≤ 0 := by
    have t1 : Tendsto (fun μ : ℝ => √((E₁ + 1) / μ)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun μ : ℝ => (E₁ + 1) / id μ) atTop (𝓝 0))
      rw [Real.sqrt_zero] at this; exact this
    have t2 : Tendsto (fun μ : ℝ => 1 / μ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have t3 := ((((t2.add t1).const_mul (τ - σ')).const_mul Kc).const_mul (2 * A)).add ((((t1.const_mul (2 * Bf)).const_mul (L * H)).const_mul (A * (1 + X₀))).const_mul (τ - σ'))
    simp only [add_zero, mul_zero] at t3
    refine ge_of_tendsto t3 ?_
    filter_upwards [eventually_ge_atTop 1] with μ hμ
    exact main (1 / μ) μ (by positivity) hμ
  rw [hLh] at L0
  exact sub_eq_zero.1 (abs_nonpos_iff.1 L0)

end RH.GravityLaw.OnTheWall

#print axioms RH.GravityLaw.OnTheWall.ibp_err
#print axioms RH.GravityLaw.OnTheWall.weak_wave
