import Vendor.Whole.Dec31.UnfoldedOnly.Step

/-!
# The tested law at one value of Planck's constant

Twentieth file of the second half of Root II on the unfolded lattice.

* `mF`: the current of the smoothed states, tested with `h`. `gF`: their distance from the path, tested with `h`.
* **`at_time`**: at every time the derivative of `mF` is `−e^{−2t} ∫ h' ⟨k(w), w_θ⟩`, the derivative of `gF` is `mF − ∫ h ⟨k(w), w_t⟩`, and `gF` is small, all up to a constant times `err`.
* **`step_U`**: so the two sides of the tested law differ by at most a constant times the integral of `err`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.EinsteinLimit (dens₀ CutF Path cur dθ dt im_tileC coe_mem_tileC)
open RH.GravityLaw.RootIILimit (test_bound)

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff

theorem ar_root {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

theorem ar_one {r s e : ℝ} (hr : 0 ≤ r) (h1 : s ≤ e) (h2 : s ^ 2 ≤ e) : (r + s) * s ≤ (r + 1) * e := by nlinarith [mul_le_mul_of_nonneg_left h1 hr]

theorem ar_two {N r s e : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h1 : N ≤ e) (h2 : N ≤ r) (h3 : s ≤ e) : N * (r + s) ≤ (r + r) * e := by
  have a := mul_le_mul_of_nonneg_right h1 hr
  have b := (mul_le_mul_of_nonneg_right h2 hs).trans (mul_le_mul_of_nonneg_left h3 hr)
  linarith

theorem ar_three {a b x y e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : x ≤ e) (h2 : y ≤ e) : a * x + b * y ≤ (a + b) * e := by
  have := mul_le_mul_of_nonneg_left h1 ha
  have := mul_le_mul_of_nonneg_left h2 hb
  linarith

theorem ar_four {a b c d A B C D : ℝ} (h1 : |a| ≤ A) (h2 : |b| ≤ B) (h3 : |c| ≤ C) (h4 : |d| ≤ D) : |-a - b - c + d| ≤ A + B + C + D := by
  have f1 := abs_add_le (-a - b - c) d
  have f2 := abs_sub (-a - b) c
  have f3 := abs_sub (-a) b
  rw [abs_neg] at f3
  linarith

theorem ar_five {a b c d A B C D : ℝ} (h1 : |a| ≤ A) (h2 : |b| ≤ B) (h3 : |c| ≤ C) (h4 : |d| ≤ D) : |a + b - c + d| ≤ A + B + C + D := by
  have f1 := abs_add_le (a + b - c) d
  have f2 := abs_sub (a + b) c
  have f3 := abs_add_le a b
  linarith

section time

variable {L σ τ : ℝ} {w : ℝ × ℝ → ℂ} {χ χ₂ : ℂ → ℝ} {K K₂ : Set ℍ} {U : Set ℂ} {α β s₀ C₀ ρ₁ A₀ A₁ B₀ B₁ : ℝ} {h : Test L}

/-- The smoothed state at the time `s`. -/
def uS {L ħ : ℝ} (hL : 0 < L) (hħ : 0 < ħ) {n : ℕ} (μ : ℝ) (q : ℝ → QU n 1) (s : ℝ) : QU n 1 := smU hL hħ μ s (embU n 1 (q s))

/-- **The current of the smoothed states**, tested with `h`. -/
def mF {ħ : ℝ} (hL : 0 < L) (hħ : 0 < ħ) {n : ℕ} (hc : Cut χ χ₂ K K₂ α β s₀ C₀) {B : ℝ} (hj : ∀ j : Fin (n + 1), Inv (tg j (siteU (N := n) χ j)) B) (h : Test L) (μ : ℝ) (q : ℝ → QU n 1) (s : ℝ) : ℝ :=
  ∑ j, h.1 (pls L n j) * (ħ * cu hc j (hj j) (uS hL hħ μ q s))

/-- **Their distance from the path**, tested with `h`. -/
def gF {ħ : ℝ} (hL : 0 < L) (hħ : 0 < ħ) {n : ℕ} (w : ℝ × ℝ → ℂ) (α β : ℝ) {Bf : ℝ} (hk : ∀ (j : Fin (n + 1)) (k : Fin 3), Inv (tg j (siteU (N := n) (fk χ k) j)) Bf) (h : Test L) (μ : ℝ) (q : ℝ → QU n 1) (s : ℝ) : ℝ :=
  L / ((n : ℝ) + 1) * ∑ j, h.1 (pls L n j) * ∑ k, ck α β k (w (s, pls L n j)) * ps (hk j k) (uS hL hħ μ q s)

/-- The samples of the path. -/
def smq (L : ℝ) (n : ℕ) (w : ℝ × ℝ → ℂ) (t : ℝ) (j : Fin (n + 1)) : ℂ := w (t, pls L n j)

/-- A weighted sum over the points with the spacing. -/
theorem sum_pl (hL : 0 < L) {n : ℕ} {a x : Fin (n + 1) → ℝ} {H X : ℝ} (hH : 0 ≤ H) (ha : ∀ j, |a j| ≤ H) (hx : ∀ j, a j ≠ 0 → |x j| ≤ X) (hX : 0 ≤ X) : |L / ((n : ℝ) + 1) * ∑ j, a j * x j| ≤ L * H * X := by
  have h1 : |∑ j, a j * x j| ≤ ((n : ℝ) + 1) * (H * X) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => show |a j * x j| ≤ H * X by
      by_cases h0 : a j = 0
      · rw [h0, zero_mul, abs_zero]; positivity
      · rw [abs_mul]; exact mul_le_mul (ha j) (hx j h0) (abs_nonneg _) hH).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ L / ((n : ℝ) + 1) * (((n : ℝ) + 1) * (H * X)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by field_simp

set_option maxHeartbeats 6400000 in
/-- **The three functions of the time at one time.** -/
theorem at_time (hl : Loc L σ τ w χ χ₂ K K₂ U α β s₀ C₀ ρ₁ A₀ A₁ B₀ B₁ h) {b : ℂ → ℝ} {D : ℝ} (hb : BumpS b D) {E : ℝ} (hE0 : 0 ≤ E) :
    ∃ Kc ρ₀ Y B Bf : ℝ, 0 ≤ Kc ∧ 0 < ρ₀ ∧ 0 ≤ Y ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (hj : ∀ j : Fin (n + 1), Inv (tg j (siteU (N := n) χ j)) B) (hk : ∀ (j : Fin (n + 1)) (k : Fin 3), Inv (tg j (siteU (N := n) (fk χ k) j)) Bf) (j₀ : Fin (n + 1)),
      j₀ ∈ arcJ L n A₀ A₁ ∧ ∀ {ħ μ ρ e a' b' t : ℝ} (hħ : 0 < ħ) {q : ℝ → QU n 1}, kap L ħ n ≤ 1 → 1 ≤ μ → 0 < ρ → ρ ≤ ρ₀ → t ∈ Icc σ τ → t ∈ Ioo a' b' → (sysU hl.hL hħ n).SolOn q a' b' → ‖embU n 1 (q t)‖ = 1 → kap L ħ n * en (epl ħ t) (q t) ≤ E →
        ∫ z, thF b (arcJ L n A₀ A₁) (smq L n w t) ρ j₀ z ^ 2 * ‖embU n 1 (q t) z‖ ^ 2 ∂muU n ≤ e → ∃ m' g' : ℝ, HasDerivAt (mF hl.hL hħ hl.cut hj h μ q) m' t ∧ HasDerivAt (gF hl.hL hħ w α β hk h μ q) g' t ∧
          |m' + Real.exp (-2 * t) * ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * cur α β (w (t, θ)) (dθ w (t, θ))| ≤ Kc * err n ρ √(farN L ħ n μ (2 * (Y * D * ρ⁻¹)) e) (rie L n h α β w t) √((E + 1) / μ) ∧
          |g' - mF hl.hL hħ hl.cut hj h μ q t + ∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (w (t, θ)) (dt w (t, θ))| ≤ Kc * err n ρ √(farN L ħ n μ (2 * (Y * D * ρ⁻¹)) e) (rie L n h α β w t) √((E + 1) / μ) ∧
          |gF hl.hL hħ w α β hk h μ q t| ≤ Kc * err n ρ √(farN L ħ n μ (2 * (Y * D * ρ⁻¹)) e) (rie L n h α β w t) √((E + 1) / μ) := by
  have hL := hl.hL
  have hc := hl.cut
  have hw := hl.hw
  obtain ⟨R, H, Cc, Cd, Q, I₀, hR, hH0, hCc, hCd, hQ, hI₀, hH, cst⟩ := consts hl
  obtain ⟨B, B', hB, hB', sinv⟩ := exists_site hc.one
  obtain ⟨Bf, hBf, finv⟩ := fk_inv hc.one
  obtain ⟨A, hA0, hA⟩ := cov_all hc.one α β (R + 1)
  obtain ⟨C₁, ρ₂, hC₁, hρ₂, n₁, good⟩ := flux_good hL hl.hσ.le hw hc hl.hχ (fun t ht θ => hl.nbhd t ht θ _ (by rw [sub_self, norm_zero]; exact hl.hρ.le)) hl.arc h hl.supp
  obtain ⟨C₂, hC₂, bad⟩ := flux_bad hL hc hl.hχ h
  have hC₀ := hc.const
  obtain ⟨Cn, hCn⟩ : ∃ Cn, Cn = 8 * (|β| * (R + 1) ^ 2 + 2 * (|α| + |β| * (R + 1)) * (R + 1)) := ⟨_, rfl⟩
  have hCn0 : 0 ≤ Cn := by
    have : 0 ≤ R + 1 := by linarith
    rw [hCn]; positivity
  -- a point of the lattice on the arc
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (L / (A₁ - A₀))
  have hAA : A₀ < A₁ := hl.arc.b.trans_le (hl.arc.c.trans hl.arc.d.le)
  have jex : ∀ n ≥ n₂, ∃ j₀ : Fin (n + 1), j₀ ∈ arcJ L n A₀ A₁ := fun n hn => by
    have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨a, ha⟩ : ∃ a, a = L / ((n : ℝ) + 1) := ⟨_, rfl⟩
    have ha0 : 0 < a := by rw [ha]; positivity
    have h1 : a < A₁ - A₀ := by
      have h0 : (n₂ : ℝ) ≤ n := by exact_mod_cast hn
      have h2 : L / (A₁ - A₀) < (n : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ (by linarith)] at h2
      rw [ha, div_lt_iff₀ hm]; linarith
    have h3 := Nat.le_ceil (A₀ / a)
    have h4 := Nat.ceil_lt_add_one (show 0 ≤ A₀ / a by have := hl.arc.a; positivity)
    rw [div_le_iff₀ ha0] at h3
    have h5 : (⌈A₀ / a⌉₊ : ℝ) * a < A₀ + a := by
      have := mul_lt_mul_of_pos_right h4 ha0
      rwa [add_mul, div_mul_cancel₀ _ ha0.ne', one_mul] at this
    have h6 : ⌈A₀ / a⌉₊ < n + 1 := by
      have h7 : (⌈A₀ / a⌉₊ : ℝ) * a < ((n + 1 : ℕ) : ℝ) * a := by
        have : ((n + 1 : ℕ) : ℝ) * a = L := by rw [ha]; push_cast; field_simp
        rw [this]; linarith [hl.arc.e]
      exact_mod_cast lt_of_mul_lt_mul_right h7 ha0.le
    exact ⟨⟨⌈A₀ / a⌉₊, h6⟩, mem_arcJ.2 ⟨by rw [← ha]; exact h3, by rw [← ha]; show (⌈A₀ / a⌉₊ : ℝ) * a ≤ A₁; linarith⟩⟩
  -- the constants of the nine terms
  obtain ⟨b₁, hb₁⟩ : ∃ x, x = √(8 * C₀ ^ 2 * B ^ 2) := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ x, x = √(2 * B' ^ 2 + 16 * B ^ 2) := ⟨_, rfl⟩
  obtain ⟨r₁, hr₁⟩ : ∃ x, x = √(E + 1) := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂⟩ : ∃ x, x = √(2 * L) := ⟨_, rfl⟩
  obtain ⟨X₀, hX₀⟩ : ∃ x, x = Real.exp (-2 * σ) := ⟨_, rfl⟩
  have hb₁0 : 0 ≤ b₁ := hb₁ ▸ Real.sqrt_nonneg _
  have hb₂0 : 0 ≤ b₂ := hb₂ ▸ Real.sqrt_nonneg _
  have hr₁0 : 0 ≤ r₁ := hr₁ ▸ Real.sqrt_nonneg _
  have hr₂0 : 0 ≤ r₂ := hr₂ ▸ Real.sqrt_nonneg _
  have hX₀0 : 0 ≤ X₀ := hX₀ ▸ (Real.exp_pos _).le
  obtain ⟨T₁, hT₁⟩ : ∃ x, x = 2 * C₁ * (X₀ + (E + 1)) + (C₂ + I₀) * (X₀ + 1) + 2 * H * (b₁ * b₂ * (r₁ + 1)) + 2 * H * B * (r₂ * b₁ * (r₁ + r₁)) + 2 * X₀ * I₀ := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ x, x = 2 * H * (Cn + A) * (r₂ * r₁) + L * H * (2 * Cd + (3 * Cd * Bf + Q)) + L * H * (3 * (Cc * (2 * Bf))) + 1 + 2 * I₀ := ⟨_, rfl⟩
  obtain ⟨T₃, hT₃⟩ : ∃ x, x = L * H * (2 * Cc + 3 * Cc * Bf) := ⟨_, rfl⟩
  have hT₁0 : 0 ≤ T₁ := by rw [hT₁]; positivity
  have hT₂0 : 0 ≤ T₂ := by rw [hT₂]; positivity
  have hT₃0 : 0 ≤ T₃ := by rw [hT₃]; positivity
  refine ⟨T₁ + T₂ + T₃, min (min ρ₁ ρ₂) 1, R + 1, B, Bf, by positivity, by have := hl.hρ; positivity, by linarith, max n₁ n₂, fun n hn => ?_⟩
  choose hj h' using sinv n
  have hk := finv n
  obtain ⟨j₀, hj₀⟩ := jex n ((le_max_right _ _).trans hn)
  refine ⟨hj, hk, j₀, hj₀, fun {ħ μ ρ e a' b' t} hħ {q} hκ hμ hρ hρρ ht ht' hq hq1 hqE he => ?_⟩
  have ρa : ρ ≤ ρ₁ := hρρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ρb : ρ ≤ ρ₂ := hρρ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ρc : ρ ≤ 1 := hρρ.trans (min_le_right _ _)
  have hμ0 : 0 < μ := by linarith
  have hkp := kap_pos hL hħ n
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨cp, cI, cJ⟩ := cst t ht
  -- near the path
  have inU : ∀ θ, ∀ z : ℂ, ‖z - w (t, θ)‖ ≤ ρ → z ∈ U := fun θ z hz => hl.nbhd t ht θ z (hz.trans ρa)
  have inT : ∀ z ∈ U, z ∈ EinsteinLimit.tileC := fun z hz => hl.hχ.inside (subset_tsupport χ (by rw [Function.mem_support, hl.hχ.one _ hz]; exact one_ne_zero))
  have low : ∀ θ, ∀ z : ℂ, ‖z - w (t, θ)‖ ≤ ρ → ‖z‖ ≤ R + 1 := fun θ z hz => by
    have := norm_add_le (z - w (t, θ)) (w (t, θ))
    rw [sub_add_cancel] at this
    linarith [(cp θ).2.1]
  have hin : ∀ j ∈ arcJ L n A₀ A₁, ∀ z : ℂ, ‖z - smq L n w t j‖ ≤ ρ → z ∈ EinsteinLimit.tileC ∧ z.im ≤ R + 1 := fun j _ z hz =>
    ⟨inT z (inU _ z hz), ((le_abs_self _).trans (Complex.abs_im_le_norm z)).trans (low _ z hz)⟩
  obtain ⟨hϑ, hG⟩ := far_th hb hρ hin hj₀ (by linarith : 0 ≤ R + 1)
  obtain ⟨ϑ, hϑd⟩ : ∃ ϑ, ϑ = thF b (arcJ L n A₀ A₁) (smq L n w t) ρ j₀ := ⟨_, rfl⟩
  have thn : ∀ z, ϑ z ≠ 1 → ∃ g : W, ∀ j ∈ arcJ L n A₀ A₁, ‖((g • z j : ℍ) : ℂ) - smq L n w t j‖ ≤ ρ := fun z hz => th_near hb hρ (by rwa [hϑd] at hz)
  have thg : ∀ j ∈ arcJ L n A₀ A₁, ∀ z ∈ gset j, ϑ z ≠ 1 → ‖(z j : ℂ) - smq L n w t j‖ ≤ ρ := fun j hjJ z hz hz1 => th_gauge hb hρ hin hjJ hz (by rwa [hϑd] at hz1)
  rw [← hϑd] at hϑ hG he
  obtain ⟨G, hGd⟩ : ∃ G, G = 2 * ((R + 1) * D * ρ⁻¹) := ⟨_, rfl⟩
  rw [← hGd] at hG ⊢
  -- what is far
  have he' : ‖hϑ.cut (embU n 1 (q t))‖ ^ 2 ≤ e := by
    rw [norm_sq_ae (EventuallyEq.refl _ _)]
    refine le_trans (le_of_eq (integral_congr_ae ((hϑ.cut_ae (embU n 1 (q t))).mono fun z hz => ?_))) he
    have hz' : hϑ.cut (embU n 1 (q t)) z = (ϑ z : ℂ) * embU n 1 (q t) z := hz
    simp only [hz', norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have e0 : 0 ≤ e := (sq_nonneg _).trans he'
  obtain ⟨F, hF⟩ : ∃ F, F = farN L ħ n μ G e := ⟨_, rfl⟩
  have km : 0 < kap L ħ n * ((n : ℝ) + 1) := by positivity
  have hF0 : 0 ≤ F := by rw [hF, farN]; positivity
  have hS0 := snap hL hħ hμ0 t hϑ hG hq1.le hqE he'
  have hfle : (2 + 2 / μ) * (μ / 2 * e + 2 * G ^ 2 * (kap L ħ n * ((n : ℝ) + 1))) + (1 + 4 * G ^ 2) * (kap L ħ n * ((n : ℝ) + 1)) ≤ F := by
    have h1 : 2 / μ ≤ 2 := by rw [div_le_iff₀ hμ0]; linarith
    have h2 : 0 ≤ μ / 2 * e + 2 * G ^ 2 * (kap L ħ n * ((n : ℝ) + 1)) := by positivity
    rw [hF, farN]
    nlinarith
  have hS := hS0.mono (show E + kap L ħ n ≤ E + 1 by linarith) hfle (div_le_div_of_nonneg_right (show E + kap L ħ n ≤ E + 1 by linarith) hμ0.le)
  obtain ⟨u, hu⟩ : ∃ u, u = smU hL hħ μ t (embU n 1 (q t)) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = dsU hL hħ μ t u := ⟨_, rfl⟩
  rw [← hu, ← hp] at hS
  have huS : uS hL hħ μ q t = u := by rw [hu]; rfl
  rw [← hF]
  obtain ⟨s, hs⟩ : ∃ s, s = √F := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hs2 : s ^ 2 = F := by rw [hs]; exact Real.sq_sqrt hF0
  obtain ⟨N, hN⟩ : ∃ N, N = √((E + 1) / μ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ Real.sqrt_nonneg _
  have hN1 : N ≤ r₁ := by rw [hN, hr₁]; exact Real.sqrt_le_sqrt (div_le_self (by linarith) hμ)
  rw [← hs, ← hN]
  obtain ⟨rr, hrr⟩ : ∃ x, x = rie L n h α β w t := ⟨_, rfl⟩
  have hrr0 : 0 ≤ rr := hrr ▸ abs_nonneg _
  rw [← hrr]
  obtain ⟨er, her⟩ : ∃ x, x = err n ρ s rr N := ⟨_, rfl⟩
  have i0 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have s20 := sq_nonneg s
  have er0 : 0 ≤ er := by rw [her, err]; positivity
  have er1 : ρ + 1 / ((n : ℝ) + 1) ≤ er := by rw [her, err]; linarith
  have er2 : N ≤ er := by rw [her, err]; linarith
  have er3 : s ≤ er := by rw [her, err]; linarith
  have er4 : s ^ 2 ≤ er := by rw [her, err]; linarith
  have er5 : rr ≤ er := by rw [her, err]; linarith
  have er6 : ρ ≤ er := by linarith
  have er7 : s + s ^ 2 ≤ er := by rw [her, err]; linarith
  rw [← her]
  have x0 : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have x1 : Real.exp (-2 * t) ≤ X₀ := by rw [hX₀]; exact Real.exp_le_exp.2 (by linarith [ht.1])
  -- the norm of the smoothed state
  have nrm : 0 ≤ 1 - ‖embU n 1 u‖ ^ 2 ∧ 1 - ‖embU n 1 u‖ ^ 2 ≤ 2 * N := by
    have h1 := (smU_bounds hL hħ hμ0 t hq1.le hqE).2.2.1
    rw [← hu] at h1
    have h2 : ‖embU n 1 (q t) - embU n 1 u‖ ≤ N := by
      rw [hN]
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hμ0, mul_comm]; linarith
    have h3 := norm_sub_norm_le (embU n 1 (q t)) (embU n 1 u)
    rw [hq1] at h3
    have h4 := hS.unit
    have h5 := norm_nonneg (embU n 1 u)
    constructor <;> nlinarith
  obtain ⟨n2, hn2⟩ : ∃ x, x = ‖embU n 1 u‖ ^ 2 := ⟨_, rfl⟩
  rw [← hn2] at nrm
  have n20 : 0 ≤ n2 := hn2 ▸ sq_nonneg _
  obtain ⟨Iθ, hIθ⟩ : ∃ x, x = ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * cur α β (w (t, θ)) (dθ w (t, θ)) := ⟨_, rfl⟩
  obtain ⟨Jt, hJt⟩ : ∃ x, x = ∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (w (t, θ)) (dt w (t, θ)) := ⟨_, rfl⟩
  rw [← hIθ] at cI ⊢
  rw [← hJt] at cJ ⊢
  have hHj : ∀ j : Fin (n + 1), |h.1 (pls L n j)| ≤ H := fun j => hH _
  have root : ∀ x : ℝ, 0 ≤ x → √(x * (E + 1 + F)) ≤ √x * (r₁ + s) := fun x hx => by
    rw [Real.sqrt_mul hx]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [hr₁, hs]
    exact ar_root (add_nonneg hE0 zero_le_one) hF0
  -- the current
  have dm := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hasDerivAt_cu hL hħ hc j (hj j) (h' j) hq hμ0 ht').const_mul (h.1 (pls L n j))
  obtain ⟨m', hm'⟩ : ∃ m', m' = ∑ j, h.1 (pls L n j) * (kap L ħ n * (-(epl ħ t * wq (hc.wD j) _ (wD_le hc j) ((hj j).mulQ u)) - 2 * (⟪hc.DU j u, (hj j).cm (h' j) u⟫_ℂ).re) - 2 * ħ * (⟪embU n 1 ((hj j).mulQ p), hc.DU j u⟫_ℂ).im) := ⟨_, rfl⟩
  have dm' : HasDerivAt (mF hL hħ hc hj h μ q) m' t := by rw [hm', hp, hu]; exact dm
  have nbU : ∀ j ∈ arcJ L n A₀ A₁, ∀ z ∈ gset j, ϑ z ≠ 1 → χ =ᶠ[𝓝 (z j : ℂ)] fun _ => 1 := fun j hjJ z hz hz1 => by
    filter_upwards [hl.hχ.isOpen.mem_nhds (inU _ _ (thg j hjJ z hz hz1))] with x hx using hl.hχ.one x hx
  have t1 : |m' + Real.exp (-2 * t) * Iθ| ≤ T₁ * er := by
    have c1 := flx_cost (I := Iθ) (r := ρ + 1 / ((n : ℝ) + 1)) hL hS hc hj h hC₁ hC₂ (by positivity) (fun z hz => by
      obtain ⟨g, hg⟩ := thn z hz
      rw [hIθ]
      exact good t ht n ((le_max_left _ _).trans hn) z g ρ hρ.le ρb fun j hjA => hg j (mem_arcJ.2 hjA)) (bad n)
    have c2 := cut_cost hc hj hkp hS hB' h' hHj fun j hne => nbU j (hl.inJ hne)
    have c3 := cut_p hc hj hL hħ hS hHj
    have e1 : m' + Real.exp (-2 * t) * Iθ = -(Real.exp (-2 * t) * (dens₀ L n * ∑ j : Fin (n + 1), h.1 (j * (L / ((n : ℝ) + 1))) * wq (hc.wD j) _ (wD_le hc j) ((hj j).mulQ u)) - Real.exp (-2 * t) * Iθ * ‖embU n 1 u‖ ^ 2) -
        (∑ j, h.1 (pls L n j) * (kap L ħ n * (2 * (⟪hc.DU j u, (hj j).cm (h' j) u⟫_ℂ).re))) - (∑ j, h.1 (pls L n j) * (2 * ħ * (⟪embU n 1 ((hj j).mulQ p), hc.DU j u⟫_ℂ).im)) + Real.exp (-2 * t) * Iθ * (1 - n2) := by
      have e2 : Real.exp (-2 * t) * (dens₀ L n * ∑ j : Fin (n + 1), h.1 (j * (L / ((n : ℝ) + 1))) * wq (hc.wD j) _ (wD_le hc j) ((hj j).mulQ u)) = ∑ j, h.1 (pls L n j) * (kap L ħ n * (epl ħ t * wq (hc.wD j) _ (wD_le hc j) ((hj j).mulQ u))) := by
        rw [← mul_assoc, mul_comm (Real.exp _), ← kap_epl hħ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [pls]; ring
      rw [e2, hm', ← hn2]
      simp only [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      ring
    rw [e1]
    have q1 := root (8 * C₀ ^ 2 * B ^ 2) (by positivity)
    have q2 : √((2 * B' ^ 2 + 16 * B ^ 2) * F) = b₂ * s := by rw [Real.sqrt_mul (by positivity), hb₂, hs]
    rw [← hb₁] at q1
    rw [q2] at c2
    rw [← hN, ← hr₂] at c3
    have c2' : 2 * H * (√(8 * C₀ ^ 2 * B ^ 2 * (E + 1 + F)) * (b₂ * s)) ≤ 2 * H * (b₁ * b₂ * (r₁ + 1)) * er := by
      have a1 : (r₁ + s) * s ≤ (r₁ + 1) * er := ar_one hr₁0 er3 er4
      calc _ ≤ 2 * H * (b₁ * (r₁ + s) * (b₂ * s)) := by gcongr
        _ = 2 * H * (b₁ * b₂) * ((r₁ + s) * s) := by ring
        _ ≤ 2 * H * (b₁ * b₂) * ((r₁ + 1) * er) := mul_le_mul_of_nonneg_left a1 (by positivity)
        _ = _ := by ring
    have c3' : 2 * H * B * N * (r₂ * √(8 * C₀ ^ 2 * B ^ 2 * (E + 1 + F))) ≤ 2 * H * B * (r₂ * b₁ * (r₁ + r₁)) * er := by
      have a1 : N * (r₁ + s) ≤ (r₁ + r₁) * er := ar_two hr₁0 hs0 er2 hN1 er3
      calc _ ≤ 2 * H * B * N * (r₂ * (b₁ * (r₁ + s))) := by gcongr
        _ = 2 * H * B * (r₂ * b₁) * (N * (r₁ + s)) := by ring
        _ ≤ 2 * H * B * (r₂ * b₁) * ((r₁ + r₁) * er) := mul_le_mul_of_nonneg_left a1 (by positivity)
        _ = _ := by ring
    have c1' : C₁ * (ρ + 1 / ((n : ℝ) + 1)) * (Real.exp (-2 * t) + (E + 1)) + (C₂ + |Iθ|) * (Real.exp (-2 * t) + 1) * F ≤ (2 * C₁ * (X₀ + (E + 1)) + (C₂ + I₀) * (X₀ + 1)) * er := by
      rw [← hs2]
      have a1 : C₁ * (ρ + 1 / ((n : ℝ) + 1)) * (Real.exp (-2 * t) + (E + 1)) ≤ C₁ * er * (X₀ + (E + 1)) := by gcongr
      have a2 : (C₂ + |Iθ|) * (Real.exp (-2 * t) + 1) * s ^ 2 ≤ (C₂ + I₀) * (X₀ + 1) * er := by gcongr
      have a3 : 0 ≤ C₁ * er * (X₀ + (E + 1)) := by positivity
      linarith
    have c4 : |Real.exp (-2 * t) * Iθ * (1 - n2)| ≤ 2 * X₀ * I₀ * er := by
      rw [abs_mul, abs_mul, abs_of_pos x0, abs_of_nonneg nrm.1]
      calc _ ≤ X₀ * I₀ * (2 * er) := mul_le_mul (mul_le_mul x1 cI (abs_nonneg _) hX₀0) (nrm.2.trans (by linarith)) nrm.1 (by positivity)
        _ = _ := by ring
    refine (ar_four (c1.trans c1') (c2.trans c2') (c3.trans c3') c4).trans (le_of_eq ?_)
    rw [hT₁]; ring
  -- the position
  have hwt : ∀ θ, HasDerivAt (fun s => w (s, θ)) (dt w (t, θ)) t := fun θ => ((hw.smooth (t, θ) ht).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t θ))
  have him : ∀ θ, (w (t, θ)).im ≠ 0 := fun θ => by have := (cp θ).1; exact (by linarith : 0 < (w (t, θ)).im).ne'
  have ckt := fun θ => ck_time α β (hwt θ) (him θ)
  have dg : HasDerivAt (gF hL hħ w α β hk h μ q) (L / ((n : ℝ) + 1) * ∑ j, h.1 (pls L n j) * ∑ k, (fderiv ℝ (ck α β k) (w (t, pls L n j)) (dt w (t, pls L n j)) * ps (hk j k) u + ck α β k (w (t, pls L n j)) *
      (2 * kap L ħ n / ħ * (∑ i, ∑ b, ⟪bmul ((hk j k).gr i b) Bf ((hk j k).grad i b) (embU n 1 u), gradU i b u⟫_ℂ).im - 2 * (⟪embU n 1 p, bmul (hk j k).fn Bf (hk j k).fn_le (embU n 1 u)⟫_ℂ).re))) t := by
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun j _ => HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun k _ => ?_))
    have := ((ckt (pls L n j)).1 k).mul (hasDerivAt_ps hL hħ (hk j k) hq hμ0 ht')
    rw [← hu, ← hp] at this
    exact this
  refine ⟨m', _, dm', dg, t1.trans (mul_le_mul_of_nonneg_right (by linarith) er0), ?_, ?_⟩
  · -- the derivative of the position
    have sm1 : ∀ j, 1 / 2 ≤ (smq L n w t j).im := fun j => by
      have h1 := (cp (pls L n j)).1
      show 1 / 2 ≤ (w (t, pls L n j)).im
      linarith
    have sm2 : ∀ j, ‖smq L n w t j‖ ≤ R + 1 := fun j => by
      have h1 := (cp (pls L n j)).2.1
      show ‖w (t, pls L n j)‖ ≤ R + 1
      linarith
    have v1 := vel_cost hc hj hL hħ hS hk hHj (smq L n w t) (A := A) (δ := Cn * ρ) (by positivity) (fun j b z => hA _ (sm1 j) (sm2 j) b z) fun j hne z hz hz1 b => by
      have h1 := thg j (hl.inJ hne) z hz hz1
      have h2 : (z j : ℂ) ∈ U := inU _ _ h1
      rw [hCn]
      exact cov_near hl.hχ.isOpen hl.hχ.one (by linarith) h2 (by linarith [im_tileC (inT _ h2)]) (sm1 j) (low _ _ h1) (sm2 j) h1 b
    have cn : ∀ j, h.1 (pls L n j) ≠ 0 → ∀ z, ϑ z ≠ 1 → ∃ g : W, g • z j ∈ tile ∧ ((g • z j : ℍ) : ℂ) ∈ U ∧ ‖((g • z j : ℍ) : ℂ) - w (t, pls L n j)‖ ≤ ρ := fun j hne z hz => by
      obtain ⟨g, hg⟩ := thn z hz
      have h1 := hg j (hl.inJ hne)
      exact ⟨g, coe_mem_tileC.1 (inT _ (inU _ _ h1)), inU _ _ h1, h1⟩
    have v2 : |L / ((n : ℝ) + 1) * ∑ j, h.1 (pls L n j) * (∑ k, fderiv ℝ (ck α β k) (w (t, pls L n j)) (dt w (t, pls L n j)) * ps (hk j k) u - -cur α β (w (t, pls L n j)) (dt w (t, pls L n j)) * ‖embU n 1 u‖ ^ 2)| ≤ L * H * (2 * Cd * ρ + (3 * Cd * Bf + Q) * F) :=
      sum_pl hL hH0 hHj (fun j hne => mean_cost hS (hk j) _ _ (by positivity) (comb_near hl.hχ.one hk hρ.le (cn j hne) _ (cp _).2.2.2.1 (by rw [abs_neg]; exact (cp _).2.2.2.2) (ckt _).2) (by positivity)) (by positivity)
    have v3 : |L / ((n : ℝ) + 1) * ∑ j, h.1 (pls L n j) * ∑ k, ck α β k (w (t, pls L n j)) * (2 * (⟪embU n 1 p, bmul (hk j k).fn Bf (hk j k).fn_le (embU n 1 u)⟫_ℂ).re)| ≤ L * H * (3 * (Cc * (2 * Bf * N))) :=
      sum_pl hL hH0 hHj (fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => show _ ≤ Cc * (2 * Bf * N) by
        rw [abs_mul, hN]; exact mul_le_mul ((cp _).2.2.1 k) (pos_p hS (hk j k)) (abs_nonneg _) hCc).trans (le_of_eq (by simp)))) (by positivity)
    have e3 : L / ((n : ℝ) + 1) * (2 * kap L ħ n / ħ) = ħ := by rw [kap, dens₀]; field_simp
    obtain ⟨Sm, hSm⟩ : ∃ x, x = ∑ j : Fin (n + 1), L / ((n : ℝ) + 1) * (h.1 (pls L n j) * cur α β (w (t, pls L n j)) (dt w (t, pls L n j))) := ⟨_, rfl⟩
    have e4 : rr = |Jt - Sm| := by rw [hrr, rie, hJt, hSm]
    have e5 : L / ((n : ℝ) + 1) * ∑ j, h.1 (pls L n j) * ∑ k, (fderiv ℝ (ck α β k) (w (t, pls L n j)) (dt w (t, pls L n j)) * ps (hk j k) u + ck α β k (w (t, pls L n j)) *
      (2 * kap L ħ n / ħ * (∑ i, ∑ b, ⟪bmul ((hk j k).gr i b) Bf ((hk j k).grad i b) (embU n 1 u), gradU i b u⟫_ℂ).im - 2 * (⟪embU n 1 p, bmul (hk j k).fn Bf (hk j k).fn_le (embU n 1 u)⟫_ℂ).re)) - mF hL hħ hc hj h μ q t + Jt =
        ∑ j, h.1 (pls L n j) * (ħ * (∑ k, ck α β k (smq L n w t j) * (∑ i, ∑ b, ⟪bmul ((hk j k).gr i b) Bf ((hk j k).grad i b) (embU n 1 u), gradU i b u⟫_ℂ).im - cu hc j (hj j) u)) +
        L / ((n : ℝ) + 1) * ∑ j, h.1 (pls L n j) * (∑ k, fderiv ℝ (ck α β k) (w (t, pls L n j)) (dt w (t, pls L n j)) * ps (hk j k) u - -cur α β (w (t, pls L n j)) (dt w (t, pls L n j)) * ‖embU n 1 u‖ ^ 2) -
        L / ((n : ℝ) + 1) * ∑ j, h.1 (pls L n j) * ∑ k, ck α β k (w (t, pls L n j)) * (2 * (⟪embU n 1 p, bmul (hk j k).fn Bf (hk j k).fn_le (embU n 1 u)⟫_ℂ).re) + (n2 * (Jt - Sm) + (1 - n2) * Jt) := by
      have a1 : mF hL hħ hc hj h μ q t = ∑ j, h.1 (pls L n j) * (ħ * cu hc j (hj j) u) := by rw [mF, huS]
      have a2 : ∀ j, L / ((n : ℝ) + 1) * (h.1 (pls L n j) * ∑ k, (fderiv ℝ (ck α β k) (w (t, pls L n j)) (dt w (t, pls L n j)) * ps (hk j k) u + ck α β k (w (t, pls L n j)) *
          (2 * kap L ħ n / ħ * (∑ i, ∑ b, ⟪bmul ((hk j k).gr i b) Bf ((hk j k).grad i b) (embU n 1 u), gradU i b u⟫_ℂ).im - 2 * (⟪embU n 1 p, bmul (hk j k).fn Bf (hk j k).fn_le (embU n 1 u)⟫_ℂ).re))) =
          h.1 (pls L n j) * (ħ * (∑ k, ck α β k (smq L n w t j) * (∑ i, ∑ b, ⟪bmul ((hk j k).gr i b) Bf ((hk j k).grad i b) (embU n 1 u), gradU i b u⟫_ℂ).im - cu hc j (hj j) u)) + h.1 (pls L n j) * (ħ * cu hc j (hj j) u) +
          L / ((n : ℝ) + 1) * (h.1 (pls L n j) * (∑ k, fderiv ℝ (ck α β k) (w (t, pls L n j)) (dt w (t, pls L n j)) * ps (hk j k) u - -cur α β (w (t, pls L n j)) (dt w (t, pls L n j)) * ‖embU n 1 u‖ ^ 2)) -
          L / ((n : ℝ) + 1) * (h.1 (pls L n j) * ∑ k, ck α β k (w (t, pls L n j)) * (2 * (⟪embU n 1 p, bmul (hk j k).fn Bf (hk j k).fn_le (embU n 1 u)⟫_ℂ).re)) - n2 * (L / ((n : ℝ) + 1) * (h.1 (pls L n j) * cur α β (w (t, pls L n j)) (dt w (t, pls L n j)))) := fun j => by
        rw [← hn2]
        show _ = h.1 (pls L n j) * (ħ * (∑ k, ck α β k (w (t, pls L n j)) * _ - _)) + _ + _ - _ - _
        have a3 : ∀ x y z : Fin 3 → ℝ, ∑ k, (x k + ck α β k (w (t, pls L n j)) * (2 * kap L ħ n / ħ * y k - z k)) = ∑ k, x k + 2 * kap L ħ n / ħ * ∑ k, ck α β k (w (t, pls L n j)) * y k - ∑ k, ck α β k (w (t, pls L n j)) * z k := fun x y z => by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [a3]
        linear_combination (h.1 (pls L n j) * ∑ k, ck α β k (w (t, pls L n j)) * (∑ i, ∑ b, ⟪bmul ((hk j k).gr i b) Bf ((hk j k).grad i b) (embU n 1 u), gradU i b u⟫_ℂ).im) * e3
      rw [a1, Finset.mul_sum, Finset.sum_congr rfl fun j _ => a2 j, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum (s := Finset.univ) (a := n2), ← hSm, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [e5]
    rw [← hs, ← hr₂, ← hr₁] at v1
    have v1' : 2 * H * (Cn * ρ + A * s) * (r₂ * r₁) ≤ 2 * H * (Cn + A) * (r₂ * r₁) * er := by
      have a1 : Cn * ρ + A * s ≤ (Cn + A) * er := ar_three hCn0 hA0 er6 er3
      calc _ ≤ 2 * H * ((Cn + A) * er) * (r₂ * r₁) := by gcongr
        _ = _ := by ring
    have v2' : L * H * (2 * Cd * ρ + (3 * Cd * Bf + Q) * F) ≤ L * H * (2 * Cd + (3 * Cd * Bf + Q)) * er := by
      rw [← hs2]
      have a1 : 2 * Cd * ρ + (3 * Cd * Bf + Q) * s ^ 2 ≤ (2 * Cd + (3 * Cd * Bf + Q)) * er := ar_three (by positivity) (by positivity) er6 er4
      calc _ ≤ L * H * ((2 * Cd + (3 * Cd * Bf + Q)) * er) := mul_le_mul_of_nonneg_left a1 (by positivity)
        _ = _ := by ring
    have v3' : L * H * (3 * (Cc * (2 * Bf * N))) ≤ L * H * (3 * (Cc * (2 * Bf))) * er := by
      calc _ = L * H * (3 * (Cc * (2 * Bf))) * N := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left er2 (by positivity)
    have v4 : |n2 * (Jt - Sm) + (1 - n2) * Jt| ≤ (1 + 2 * I₀) * er := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg n20, abs_of_nonneg nrm.1, ← e4]
      have a1 : n2 * rr ≤ er := (mul_le_of_le_one_left hrr0 (by linarith [nrm.1])).trans er5
      have a2 : (1 - n2) * |Jt| ≤ 2 * er * I₀ := mul_le_mul (nrm.2.trans (by linarith)) cJ (abs_nonneg _) (by positivity)
      linarith
    obtain ⟨y1, hy1⟩ : ∃ y, y = ∑ j, h.1 (pls L n j) * (ħ * (∑ k, ck α β k (smq L n w t j) * (∑ i, ∑ b, ⟪bmul ((hk j k).gr i b) Bf ((hk j k).grad i b) (embU n 1 u), gradU i b u⟫_ℂ).im - cu hc j (hj j) u)) := ⟨_, rfl⟩
    obtain ⟨y2, hy2⟩ : ∃ y, y = L / ((n : ℝ) + 1) * ∑ j, h.1 (pls L n j) * (∑ k, fderiv ℝ (ck α β k) (w (t, pls L n j)) (dt w (t, pls L n j)) * ps (hk j k) u - -cur α β (w (t, pls L n j)) (dt w (t, pls L n j)) * ‖embU n 1 u‖ ^ 2) := ⟨_, rfl⟩
    obtain ⟨y3, hy3⟩ : ∃ y, y = L / ((n : ℝ) + 1) * ∑ j, h.1 (pls L n j) * ∑ k, ck α β k (w (t, pls L n j)) * (2 * (⟪embU n 1 p, bmul (hk j k).fn Bf (hk j k).fn_le (embU n 1 u)⟫_ℂ).re) := ⟨_, rfl⟩
    rw [← hy1] at v1 ⊢
    rw [← hy2] at v2 ⊢
    rw [← hy3] at v3 ⊢
    have g4 : T₂ * er ≤ (T₁ + T₂ + T₃) * er := mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg (le_add_of_nonneg_left hT₁0) hT₃0) er0
    refine le_trans ((ar_five (v1.trans v1') (v2.trans v2') (v3.trans v3') v4).trans (le_of_eq ?_)) g4
    rw [hT₂]; ring
  · -- the position itself
    have cn : ∀ j, h.1 (pls L n j) ≠ 0 → ∀ z, ϑ z ≠ 1 → ∃ g : W, g • z j ∈ tile ∧ ((g • z j : ℍ) : ℂ) ∈ U ∧ ‖((g • z j : ℍ) : ℂ) - w (t, pls L n j)‖ ≤ ρ := fun j hne z hz => by
      obtain ⟨g, hg⟩ := thn z hz
      have h1 := hg j (hl.inJ hne)
      exact ⟨g, coe_mem_tileC.1 (inT _ (inU _ _ h1)), inU _ _ h1, h1⟩
    have v2 : |L / ((n : ℝ) + 1) * ∑ j, h.1 (pls L n j) * (∑ k, ck α β k (w (t, pls L n j)) * ps (hk j k) u - 0 * ‖embU n 1 u‖ ^ 2)| ≤ L * H * (2 * Cc * ρ + (3 * Cc * Bf + 0) * F) :=
      sum_pl hL hH0 hHj (fun j hne => mean_cost hS (hk j) _ _ (by positivity) (comb_near hl.hχ.one hk hρ.le (cn j hne) _ (cp _).2.2.1 (by simp) (ck_rel α β (him _))) (by positivity)) (by positivity)
    have e6 : gF hL hħ w α β hk h μ q t = L / ((n : ℝ) + 1) * ∑ j, h.1 (pls L n j) * (∑ k, ck α β k (w (t, pls L n j)) * ps (hk j k) u - 0 * ‖embU n 1 u‖ ^ 2) := by
      rw [gF, huS]; simp only [zero_mul, sub_zero]
    rw [e6]
    refine v2.trans ?_
    have g4 : T₃ * er ≤ (T₁ + T₂ + T₃) * er := mul_le_mul_of_nonneg_right (by linarith) er0
    refine le_trans ?_ g4
    rw [← hs2, hT₃]
    have b1 : 2 * Cc * ρ + (3 * Cc * Bf + 0) * s ^ 2 ≤ (2 * Cc + 3 * Cc * Bf) * er := by rw [add_zero]; exact ar_three (by positivity) (by positivity) er6 er4
    calc _ ≤ L * H * ((2 * Cc + 3 * Cc * Bf) * er) := mul_le_mul_of_nonneg_left b1 (by positivity)
      _ = _ := by ring

end time

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.at_time
