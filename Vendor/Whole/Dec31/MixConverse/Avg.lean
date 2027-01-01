import Vendor.Whole.Dec31.MixConverse.Cut
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A cut-off that sees a whole path

Second file of the converse for mixtures. `avg` is the share of the points of a configuration that are away from the points `q`. It is a mean over `N` points, so its gradient at one point is at most a constant over `N`: this is what makes the commutator of `Cut.lean` bounded.

* `gOne c`: `1` up to `c/4`, `0` from `c/2` on. `tOne c`: `1` between `c/4` and `c/2`, `0` at `0` and from `c` on.
* **`exists_cut`**: the factor `gOne (avg)`, its square, and the square of the cut-off `tOne (avg)`, with their gradients.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.MixConverse

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit RH.GravityLaw.EinsteinLimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate

variable {N : ℕ}

/-! ## 1. Functions of one variable -/

def gOne (c s : ℝ) : ℝ := 1 - Real.smoothTransition (4 * s / c - 1)
def tOne (c s : ℝ) : ℝ := Real.smoothTransition (4 * s / c) * Real.smoothTransition (2 - 2 * s / c)

theorem smooth_g (c : ℝ) : ContDiff ℝ 1 (gOne c) := contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
theorem smooth_t (c : ℝ) : ContDiff ℝ 1 (tOne c) := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem g_mem (c s : ℝ) : 0 ≤ gOne c s ∧ gOne c s ≤ 1 := ⟨sub_nonneg.2 (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩
theorem t_mem (c s : ℝ) : 0 ≤ tOne c s ∧ tOne c s ≤ 1 := ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩

variable {c : ℝ} (hc : 0 < c)
include hc

theorem g_one {s : ℝ} (h : s ≤ c / 4) : gOne c s = 1 := by
  rw [gOne, Real.smoothTransition.zero_of_nonpos, sub_zero]
  rw [sub_nonpos, div_le_one hc]; linarith

theorem g_zero {s : ℝ} (h : c / 2 ≤ s) : gOne c s = 0 := by
  rw [gOne, Real.smoothTransition.one_of_one_le, sub_self]
  rw [le_sub_iff_add_le, le_div_iff₀ hc]; linarith

theorem t_zero {s : ℝ} (h : s ≤ 0 ∨ c ≤ s) : tOne c s = 0 := by
  rcases h with h | h
  · rw [tOne, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le), zero_mul]
  · rw [tOne, Real.smoothTransition.zero_of_nonpos (x := 2 - 2 * s / c), mul_zero]
    rw [sub_nonpos, le_div_iff₀ hc]; linarith

theorem t_one {s : ℝ} (h1 : c / 4 ≤ s) (h2 : s ≤ c / 2) : tOne c s = 1 := by
  rw [tOne, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hc]; linarith
  · rw [le_div_iff₀ hc]; linarith

/-- The derivative of a function of `gOne` lives where `tOne = 1`. -/
theorem deriv_le {φ : ℝ → ℝ} (h1 : ∀ s, s ≤ c / 4 → φ s = 1) (h0 : ∀ s, c / 2 ≤ s → φ s = 0) {B : ℝ} {s : ℝ} (hB : |deriv φ s| ≤ B) : |deriv φ s| ≤ B * tOne c s := by
  by_cases ha : s < c / 4
  · have : φ =ᶠ[𝓝 s] fun _ => 1 := by filter_upwards [gt_mem_nhds ha] with u hu using h1 u (le_of_lt hu)
    rw [this.deriv_eq, deriv_const, abs_zero]
    exact mul_nonneg ((abs_nonneg _).trans hB) (t_mem c s).1
  by_cases hb : c / 2 < s
  · have : φ =ᶠ[𝓝 s] fun _ => 0 := by filter_upwards [lt_mem_nhds hb] with u hu using h0 u (le_of_lt hu)
    rw [this.deriv_eq, deriv_const, abs_zero]
    exact mul_nonneg ((abs_nonneg _).trans hB) (t_mem c s).1
  rw [t_one hc (not_lt.1 ha) (not_lt.1 hb), mul_one]; exact hB

omit hc in
theorem deriv_bd {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) : ∃ B, 0 ≤ B ∧ ∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ B ∧ |deriv φ s| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨B', hB'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (hφ.continuous_deriv le_rfl).continuousOn
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  exact ⟨max B B', ((norm_nonneg _).trans (hB 0 h0)).trans (le_max_left _ _), fun s hs => ⟨(hB s hs).trans (le_max_left _ _), (hB' s hs).trans (le_max_right _ _)⟩⟩
omit hc

/-! ## 2. The share of the points that are away -/

/-- The share of the points away from `q`; `b` is a bump and `r` its size. -/
def avg (b : ℂ → ℝ) (r : ℝ) (q ζ : Fin N → ℂ) : ℝ := ∑ j, 1 / (N : ℝ) * (1 - b (r⁻¹ • (ζ j - q j)))

section
variable {b : ℂ → ℝ} {B : ℝ} (hb : ContDiff ℝ 1 b) (h0 : ∀ u, 0 ≤ b u) (h1 : ∀ u, b u ≤ 1) (hB : ∀ u, ‖fderiv ℝ b u‖ ≤ B) (hz : ∀ u, 1 < ‖u‖ → fderiv ℝ b u = 0)

include h0 h1 in
theorem avg_mem (hN : 1 ≤ N) (r : ℝ) (q ζ : Fin N → ℂ) : avg b r q ζ ∈ Icc (0 : ℝ) 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (sub_nonneg.2 (h1 _))
  · calc _ ≤ ∑ _j : Fin N, 1 / (N : ℝ) := Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (by positivity) (sub_le_self _ (h0 _))
      _ = 1 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

include hb in
theorem smooth_one (r : ℝ) (q : ℂ) : ContDiff ℝ 1 fun x : ℂ => 1 / (N : ℝ) * (1 - b (r⁻¹ • (x - q))) := contDiff_const.mul (contDiff_const.sub (hb.comp (ContDiff.const_smul r⁻¹ (contDiff_id.sub contDiff_const))))

include hb in
theorem smooth_avg (r : ℝ) (q : Fin N → ℂ) : ContDiff ℝ 1 (avg b r q) := ContDiff.sum fun j _ => (smooth_one hb r (q j)).comp (contDiff_apply ℝ ℂ j)

include hb hB hz in
/-- **The gradient of the share at one point is at most a constant over `N`.** -/
theorem avg_grad (hN : 1 ≤ N) {A r : ℝ} (hA : 0 ≤ A) (hr : 0 < r) (hr1 : r ≤ 1) {q : Fin N → ℂ} (hq : ∀ j, |(q j).im| ≤ A) (i : Fin N) (z : Fin N → ℍ) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    |(z i).im * fderiv ℝ (avg b r q) (cz z) (Pi.single i v)| ≤ (A + 1) * B / r / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have e1 : fderiv ℝ (avg b r q) (cz z) (Pi.single i v) = _ := Fac.fderiv_sum (g := fun j x => 1 / (N : ℝ) * (1 - b (r⁻¹ • (x - q j)))) (fun j => smooth_one hb r (q j)) (cz z) i v
  obtain ⟨u, hu⟩ : ∃ u, u = r⁻¹ • (cz z i - q i) := ⟨_, rfl⟩
  have e2 : fderiv ℝ (fun x : ℂ => 1 / (N : ℝ) * (1 - b (r⁻¹ • (x - q i)))) (cz z i) v = -(1 / (N : ℝ) * (r⁻¹ * fderiv ℝ b u v)) := by
    have a1 : HasFDerivAt b (fderiv ℝ b (r⁻¹ • (cz z i - q i))) (r⁻¹ • (cz z i - q i)) := (hb.differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have a2 : HasFDerivAt (fun x : ℂ => r⁻¹ • (x - q i)) (r⁻¹ • ContinuousLinearMap.id ℝ ℂ) (cz z i) := ((hasFDerivAt_id (𝕜 := ℝ) (cz z i)).sub_const (q i)).const_smul r⁻¹
    have a3 := ((a1.comp (cz z i) a2).const_sub 1).const_mul (1 / (N : ℝ))
    have a4 : fderiv ℝ (fun x : ℂ => 1 / (N : ℝ) * (1 - b (r⁻¹ • (x - q i)))) (cz z i) = _ := a3.fderiv
    rw [a4, hu]
    simp
  have hy := (z i).im_pos
  have hr' : 0 < r⁻¹ := inv_pos.2 hr
  rw [e1, e2, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos hy, abs_of_pos hr', abs_of_pos (by positivity : 0 < 1 / (N : ℝ))]
  by_cases hfar : 1 < ‖u‖
  · rw [hz _ hfar]
    simp only [zero_apply, abs_zero, mul_zero]
    positivity
  · have a1 : ‖(z i : ℂ) - q i‖ ≤ r := by
      have := not_lt.1 hfar
      rw [hu, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div, div_le_one hr] at this
      exact this
    have a2 : (z i).im ≤ A + 1 := by
      have b1 := (Complex.abs_im_le_norm _).trans a1
      rw [Complex.sub_im, coe_im] at b1
      linarith [(abs_le.1 b1).2, (abs_le.1 (hq i)).2]
    have a3 : |fderiv ℝ b u v| ≤ B := ((fderiv ℝ b u).le_opNorm v).trans ((mul_le_mul (hB _) hv (norm_nonneg _) hB0).trans (mul_one B).le)
    calc _ ≤ (A + 1) * (1 / (N : ℝ) * (r⁻¹ * B)) := by gcongr
      _ = _ := by field_simp

include hb h0 h1 hB hz in
/-- A function of the share as a factor. -/
theorem fac_avg (hN : 1 ≤ N) {A r : ℝ} (hA : 0 ≤ A) (hr : 0 < r) (hr1 : r ≤ 1) {q : Fin N → ℂ} (hq : ∀ j, |(q j).im| ≤ A) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {D : ℝ} (hD : ∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ D ∧ |deriv φ s| ≤ D) :
    Fac (fun ζ => φ (avg b r q ζ)) (D + D * ((A + 1) * B / r)) ∧ ∀ (k : Comp N) (z : Fin N → ℍ), ∃ g : ℝ, |g| ≤ (A + 1) * B / r / N ∧ Fac.gc (fun ζ => φ (avg b r q ζ)) k z = deriv φ (avg b r q (cz z)) * g := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hQ : 0 ≤ (A + 1) * B / r := by positivity
  have hQN : (A + 1) * B / r / N ≤ (A + 1) * B / r := div_le_self hQ hN1
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 ⟨le_rfl, zero_le_one⟩).1
  have hd : ∀ (z : Fin N → ℍ) (w : Fin N → ℂ), fderiv ℝ (fun ζ => φ (avg b r q ζ)) (cz z) w = deriv φ (avg b r q (cz z)) * fderiv ℝ (avg b r q) (cz z) w := fun z w => by
    have a1 : HasFDerivAt (avg b r q) (fderiv ℝ (avg b r q) (cz z)) (cz z) := ((smooth_avg hb r q).differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have a2 : HasDerivAt φ (deriv φ (avg b r q (cz z))) (avg b r q (cz z)) := (hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt
    have a3 : fderiv ℝ (fun ζ => φ (avg b r q ζ)) (cz z) = _ := (a2.comp_hasFDerivAt (cz z) a1).fderiv
    rw [a3]; simp
  have hg : ∀ (k : Comp N) (z : Fin N → ℍ), ∃ g : ℝ, |g| ≤ (A + 1) * B / r / N ∧ Fac.gc (fun ζ => φ (avg b r q ζ)) k z = deriv φ (avg b r q (cz z)) * g := fun k z => by
    rcases k with _ | ⟨i, _ | _⟩
    · exact ⟨0, by rw [abs_zero]; positivity, by simp [Fac.gc]⟩
    · exact ⟨_, avg_grad hb hB hz hN hA hr hr1 hq i z (v := Complex.I) (by simp), by
        show (z i).im * fderiv ℝ (fun ζ => φ (avg b r q ζ)) (cz z) (Pi.single i Complex.I) = _
        rw [hd]; ring⟩
    · exact ⟨_, avg_grad hb hB hz hN hA hr hr1 hq i z (v := 1) (by simp), by
        show (z i).im * fderiv ℝ (fun ζ => φ (avg b r q ζ)) (cz z) (Pi.single i 1) = _
        rw [hd]; ring⟩
  have hbd : ∀ (k : Comp N) (z : Fin N → ℍ), |Fac.gc (fun ζ => φ (avg b r q ζ)) k z| ≤ D + D * ((A + 1) * B / r) := fun k z => by
    obtain ⟨g, h2, h3⟩ := hg k z
    rw [h3, abs_mul]
    have := mul_le_mul (hD _ (avg_mem h0 h1 hN r q (cz z))).2 (h2.trans hQN) (abs_nonneg _) hD0
    linarith
  refine ⟨⟨(hφ.comp (smooth_avg hb r q)).contDiffOn, fun z => ?_, fun i z => hbd (some (i, true)) z, fun i z => hbd (some (i, false)) z⟩, hg⟩
  have := (hD _ (avg_mem h0 h1 hN r q (cz z))).1
  have h5 : 0 ≤ D * ((A + 1) * B / r) := by positivity
  linarith
end

/-! ## 3. The cut-off and its data -/

/-- What is used of a cut-off: the factor `G`, its square, and the cut-off `ϑ` where its gradient lives; `p` bounds the gradients. -/
structure CutD (G : (Fin N → ℂ) → ℝ) (ϑ : (Fin N → ℍ) → ℝ) (K p : ℝ) : Prop where
  fac : Fac G K
  facSq : Fac (fun ζ => G ζ ^ 2) K
  facT : ∃ T : (Fin N → ℂ) → ℝ, Fac T K ∧ (∀ z, T (cz z) = ϑ z ^ 2) ∧ ∀ (k : Comp N) (z : Fin N → ℍ), ∃ g : ℝ, |g| ≤ p ∧ Fac.gc T k z = 2 * ϑ z * g
  mem : ∀ z : Fin N → ℍ, 0 ≤ G (cz z) ∧ G (cz z) ≤ 1
  cont : Continuous ϑ
  nonneg : ∀ z, 0 ≤ ϑ z
  le_one : ∀ z, ϑ z ≤ 1
  grad : ∀ k z, |Fac.gc G k z| ≤ p * ϑ z
  gradSq : ∀ k z, |Fac.gc (fun ζ => G ζ ^ 2) k z| ≤ p * ϑ z

/-- **The cut-off round a path.** `b` is the same bump for all, and the constants do not depend on the number of points. -/
theorem exists_cut {A r : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hr : 0 < r) (hr1 : r ≤ 1) : ∃ b : ℂ → ℝ, (∀ u, 0 ≤ b u) ∧ (∀ u, b u ≤ 1) ∧ (∀ u, ‖u‖ ≤ 1 / 2 → b u = 1) ∧ (∀ u, 1 ≤ ‖u‖ → b u = 0) ∧
    ∃ K P : ℝ, 0 ≤ P ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ q : Fin N → ℂ, (∀ j, |(q j).im| ≤ A) → CutD (fun ζ => gOne c (avg b r q ζ)) (fun z => tOne c (avg b r q (cz z))) K (P / N) := by
  obtain ⟨b, B, hB0, hb, h0, h1, hone, hzero, hB, hz⟩ := Fac.exists_bump
  refine ⟨b, h0, h1, hone, hzero, ?_⟩
  obtain ⟨D₁, d1, e1⟩ := deriv_bd (smooth_g c)
  obtain ⟨D₂, d2, e2⟩ := deriv_bd ((smooth_g c).pow 2)
  obtain ⟨D₃, d3, e3⟩ := deriv_bd ((smooth_t c).pow 2)
  obtain ⟨D₄, d4, e4⟩ := deriv_bd (smooth_t c)
  obtain ⟨D, hDd⟩ : ∃ D, D = D₁ + D₂ + D₃ + D₄ := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hDd]; positivity
  have up : ∀ {φ : ℝ → ℝ} {D' : ℝ}, D' ≤ D → (∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ D' ∧ |deriv φ s| ≤ D') → ∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ D ∧ |deriv φ s| ≤ D := fun h H s hs => ⟨(H s hs).1.trans h, (H s hs).2.trans h⟩
  have e1 := up (by rw [hDd]; linarith) e1
  have e2 := up (by rw [hDd]; linarith) e2
  have e3 := up (by rw [hDd]; linarith) e3
  have e4 := up (by rw [hDd]; linarith) e4
  have hQ : 0 ≤ (A + 1) * B / r := by positivity
  refine ⟨D + D * ((A + 1) * B / r), D * ((A + 1) * B / r), by positivity, fun {N} hN q hq => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨f1, g1⟩ := fac_avg hb h0 h1 hB hz hN hA hr hr1 hq (smooth_g c) e1
  obtain ⟨f2, g2⟩ := fac_avg hb h0 h1 hB hz hN hA hr hr1 hq ((smooth_g c).pow 2) e2
  obtain ⟨f3, g3⟩ := fac_avg hb h0 h1 hB hz hN hA hr hr1 hq ((smooth_t c).pow 2) e3
  have mem := fun z : Fin N → ℍ => avg_mem h0 h1 hN r q (cz z)
  have lim : ∀ {φ : ℝ → ℝ}, (∀ s, s ≤ c / 4 → φ s = 1) → (∀ s, c / 2 ≤ s → φ s = 0) → (∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ D ∧ |deriv φ s| ≤ D) → ∀ (z : Fin N → ℍ) (g : ℝ), |g| ≤ (A + 1) * B / r / N →
      |deriv φ (avg b r q (cz z)) * g| ≤ D * ((A + 1) * B / r) / N * tOne c (avg b r q (cz z)) := fun {φ} a1 a2 a3 z g hg => by
    have h5 := deriv_le hc a1 a2 (a3 _ (mem z)).2
    rw [abs_mul]
    calc _ ≤ D * tOne c (avg b r q (cz z)) * ((A + 1) * B / r / N) := mul_le_mul h5 hg (abs_nonneg _) (mul_nonneg hD0 (t_mem _ _).1)
      _ = _ := by ring
  refine ⟨f1, f2, ⟨_, f3, fun z => rfl, fun k z => ?_⟩, fun z => g_mem _ _, (smooth_t c).continuous.comp ((smooth_avg hb r q).continuous.comp ManyPoints.continuous_cz), fun z => (t_mem _ _).1, fun z => (t_mem _ _).2, fun k z => ?_, fun k z => ?_⟩
  · obtain ⟨g, h2, h3⟩ := g3 k z
    refine ⟨deriv (tOne c) (avg b r q (cz z)) * g, ?_, ?_⟩
    · rw [abs_mul]
      calc _ ≤ D * ((A + 1) * B / r / N) := mul_le_mul (e4 _ (mem z)).2 h2 (abs_nonneg _) hD0
        _ = _ := by ring
    · have a2 : HasDerivAt (tOne c) (deriv (tOne c) (avg b r q (cz z))) (avg b r q (cz z)) := ((smooth_t c).differentiable one_ne_zero).differentiableAt.hasDerivAt
      have a3 : deriv (fun s => tOne c s ^ 2) (avg b r q (cz z)) = _ := (a2.fun_pow 2).deriv
      have h3' : Fac.gc (fun ζ => tOne c (avg b r q ζ) ^ 2) k z = deriv (fun s => tOne c s ^ 2) (avg b r q (cz z)) * g := h3
      show Fac.gc (fun ζ => tOne c (avg b r q ζ) ^ 2) k z = _
      rw [h3', a3]; push_cast; ring
  · obtain ⟨g, h2, h3⟩ := g1 k z
    rw [h3]; exact lim (fun s => g_one hc) (fun s => g_zero hc) e1 z g h2
  · obtain ⟨g, h2, h3⟩ := g2 k z
    have h3' : Fac.gc (fun ζ => gOne c (avg b r q ζ) ^ 2) k z = deriv (gOne c ^ 2) (avg b r q (cz z)) * g := h3
    show |Fac.gc (fun ζ => gOne c (avg b r q ζ) ^ 2) k z| ≤ _
    rw [h3']
    exact lim (φ := gOne c ^ 2) (fun s hs => by simp [g_one hc hs]) (fun s hs => by simp [g_zero hc hs]) e2 z g h2

end RH.GravityLaw.MixConverse

#print axioms RH.GravityLaw.MixConverse.exists_cut
