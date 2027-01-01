import Vendor.Whole.Jan01.UnfoldedMomentum.Step
import Vendor.Whole.Jan01.UnfoldedMomentum.Mean
import Vendor.Whole.Jan01.UnfoldedMomentum.Rate
import Vendor.Whole.Jan01.UnfoldedMomentum.Coef

/-!
# The three sums of the square, at one time

Sixth file. In `square` the vectors `x` are the gradient of `∑ c_k(θ_i) g_k(z_i)` times the state. Then

* `gcur_site`: the first sum is the current of the gradients, the rate of change of the means (`ps_law`);
* **`steps_limit`**: the second, the steps against the gradients, is by `step_exp` the change of the observables along the bonds, and by summation by parts tends to `−∮ c' g(u)`; `steps_bound`: a bound that does not depend on `ħ`;
* `sq_site`: the third is the mean of one more observable;
* **`lower_at`**: the square with these sums.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.EinsteinLimit (dens₀ obsO site_mem)

open scoped Topology InnerProductSpace ComplexConjugate ContDiff

variable {N : ℕ}

/-- The mean of an observable of the point `i`. -/
def mn (f : ℂ → ℝ) (i : Fin (N + 1)) (x : HU N) : ℝ := ∫ z, tq f (z i) * ‖x z‖ ^ 2 ∂muU N

theorem ps_site {f : ℂ → ℝ} {i : Fin (N + 1)} {B : ℝ} (h : Inv (tg i (siteU (N := N) f i)) B) (u : QU N 1) : ps h u = mn f i (embU N 1 u) := by
  rw [ps, inner_bmul, mn, show (fun z => h.fn z * ((‖embU N 1 u z‖ ^ 2 : ℝ) : ℂ)) = fun z => ((tq f (z i) * ‖embU N 1 u z‖ ^ 2 : ℝ) : ℂ) from funext fun z => by
    rw [show h.fn z = ((tg i (siteU f i) z : ℝ) : ℂ) from rfl, tg_eq_tq]; push_cast; ring, integral_complex_ofReal, Complex.ofReal_re]

theorem abs_mn_le {f : ℂ → ℝ} {K : Set ℍ} (hf : SiteF f K) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ z : ℍ, |f z| ≤ B) (i : Fin (N + 1)) {x : HU N} (hx : ‖x‖ = 1) : |mn f i x| ≤ B := by
  have h1 : ∫ z, ‖x z‖ ^ 2 ∂muU N = 1 := by rw [← norm_sq_ae (EventuallyEq.refl _ _), hx, one_pow]
  have h2 := norm_integral_le_of_norm_le (f := fun z => tq f (z i) * ‖x z‖ ^ 2) ((integrable_sq x).const_mul B) (ae_of_all _ fun z => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_right (tq_bound hB hb _) (by positivity))
  rw [integral_const_mul, h1, mul_one] at h2
  exact h2

section one

variable {f f' : ℂ → ℝ} {K : Set ℍ} (hf : SiteF f K) {i : Fin (N + 1)} {B : ℝ} (h : Inv (tg i (siteU (N := N) f i)) B)
include hf

theorem gr_off {i' : Fin (N + 1)} (hi : i' ≠ i) (b : Bool) (z : Cf N) : h.gr i' b z = 0 := by
  by_contra hne
  exact hi (gr_ne i hf h hne).1

theorem bmul_zero_of {w : C(Cf N, ℂ)} {B : ℝ} (hw : ∀ z, ‖w z‖ ≤ B) (h0 : ∀ z, w z = 0) (x : HU N) : bmul w B hw x = 0 := by
  refine Lp.ext ?_
  filter_upwards [bmul_ae w hw x, Lp.coeFn_zero ℂ 2 (muU N)] with z a b
  rw [a, b, h0, zero_mul]; rfl

/-- The current of the gradient of an observable of one point. -/
theorem gcur_site (u : QU N 1) : gcur h u = ∑ b, (⟪bmul (h.gr i b) B (h.grad i b) (embU N 1 u), gradU i b u⟫_ℂ).im := by
  rw [gcur, Finset.sum_eq_single i (fun i' _ hi => Finset.sum_eq_zero fun b _ => (congrArg (fun y => (⟪y, gradU i' b u⟫_ℂ).im) (bmul_zero_of hf (w := h.gr i' b) (h.grad i' b) (gr_off hf h hi b) (embU N 1 u))).trans (by simp)) fun hi => absurd (Finset.mem_univ i) hi]

theorem gr_real' (b : Bool) (z : Cf N) : h.gr i b z = (((h.gr i b z).re : ℝ) : ℂ) := (Complex.conj_eq_iff_re.1 (h.gr_real i b z)).symm

/-- The steps against the gradient, in the state. -/
def stq (u : QU N 1) : ℝ := ∑ b, (⟪stepU i b u, bmul (h.gr i b) B (h.grad i b) (embU N 1 u)⟫_ℂ).re

omit hf in
theorem stq_int (u : QU N 1) : Integrable (fun z => (∑ b, stp i b z * (h.gr i b z).re) * ‖embU N 1 u z‖ ^ 2) (muU N) ∧ stq h u = ∫ z, (∑ b, stp i b z * (h.gr i b z).re) * ‖embU N 1 u z‖ ^ 2 ∂muU N := by
  have e : ∀ b, (fun z => conj (stepU i b u z) * bmul (h.gr i b) B (h.grad i b) (embU N 1 u) z) =ᵐ[muU N] fun z => ((stp i b z * (h.gr i b z).re * ‖embU N 1 u z‖ ^ 2 : ℝ) : ℂ) := fun b => by
    filter_upwards [stepU_ae i b u, bmul_ae (h.gr i b) (h.grad i b) (embU N 1 u)] with z a c
    have hr : h.gr i b z = (((h.gr i b z).re : ℝ) : ℂ) := (Complex.conj_eq_iff_re.1 (h.gr_real i b z)).symm
    rw [a, c, map_mul, Complex.conj_ofReal, hr, Complex.ofReal_re]
    have := Complex.conj_mul' (embU N 1 u z)
    push_cast
    linear_combination ((stp i b z : ℂ) * ((h.gr i b z).re : ℂ)) * this
  have i1 : ∀ b, Integrable (fun z => stp i b z * (h.gr i b z).re * ‖embU N 1 u z‖ ^ 2) (muU N) := fun b => by
    have := (((Lp.memLp (stepU i b u)).star.integrable_mul (Lp.memLp (bmul (h.gr i b) B (h.grad i b) (embU N 1 u)))).congr (e b)).re
    exact this.congr (ae_of_all _ fun z => Complex.ofReal_re _)
  have e2 : (fun z => (∑ b, stp i b z * (h.gr i b z).re) * ‖embU N 1 u z‖ ^ 2) = fun z => ∑ b, stp i b z * (h.gr i b z).re * ‖embU N 1 u z‖ ^ 2 := funext fun z => Finset.sum_mul _ _ _
  rw [e2]
  refine ⟨integrable_finsetSum _ fun b _ => i1 b, ?_⟩
  rw [stq, integral_finsetSum _ fun b _ => i1 b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [inner_int, integral_congr_ae (e b), integral_complex_ofReal, Complex.ofReal_re]

end one

/-- **The steps against the gradient are the change of the observable along the bond**, up to the energy of the bond. -/
theorem stq_near {f : ℂ → ℝ} {K : Set ℍ} (hf : SiteF f K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (i : Fin (N + 1)) {B : ℝ} (h : Inv (tg i (siteU (N := N) f i)) B) (u : QU N 1),
    |stq h u - (mn f (finRotate (N + 1) i) (embU N 1 u) - mn f i (embU N 1 u))| ≤ C * ‖gapC N i u‖ ^ 2 := by
  obtain ⟨C, hC, key⟩ := step_exp hf
  obtain ⟨B₀, hB₀, hb⟩ := hf.exists_bound
  refine ⟨C, hC, fun N hN i B h u => ?_⟩
  obtain ⟨i1, e1⟩ := stq_int h u
  have i2 : ∀ j, Integrable (fun z : Cf N => tq f (z j) * ‖embU N 1 u z‖ ^ 2) (muU N) := fun j => int_obs (continuous_tq hf) (tq_bound hB₀ hb) _ j
  have i3 := (sq_ae (gapC_ae i u)).1
  have e5 : (∫ z, (∑ b, stp i b z * (h.gr i b z).re) * ‖embU N 1 u z‖ ^ 2 ∂muU N) - (∫ z, tq f (z (finRotate (N + 1) i)) * ‖embU N 1 u z‖ ^ 2 ∂muU N - ∫ z, tq f (z i) * ‖embU N 1 u z‖ ^ 2 ∂muU N) =
      ∫ z, ((∑ b, stp i b z * (h.gr i b z).re) * ‖embU N 1 u z‖ ^ 2 - (tq f (z (finRotate (N + 1) i)) * ‖embU N 1 u z‖ ^ 2 - tq f (z i) * ‖embU N 1 u z‖ ^ 2)) ∂muU N := by
    rw [← integral_sub (i2 _) (i2 _)]; exact (integral_sub i1 ((i2 _).sub (i2 _))).symm
  rw [e1, mn, mn, e5, (sq_ae (gapC_ae i u)).2, ← integral_const_mul]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (i3.const_mul C) (ae_of_all _ fun z => ?_)
  have k := key N hN i h z
  have p : 0 ≤ ‖embU N 1 u z‖ ^ 2 := by positivity
  rw [show (∑ b, stp i b z * (h.gr i b z).re) * ‖embU N 1 u z‖ ^ 2 - (tq f (z (finRotate (N + 1) i)) * ‖embU N 1 u z‖ ^ 2 - tq f (z i) * ‖embU N 1 u z‖ ^ 2) =
    -((tq f (z (finRotate (N + 1) i)) - tq f (z i) - ∑ b, stp i b z * (h.gr i b z).re) * ‖embU N 1 u z‖ ^ 2) by ring, norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg p, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right k p

/-- Summation by parts on the circle. -/
theorem abel {L : ℝ} (n : ℕ) {c : ℝ → ℝ} (pc : ∀ x, c (x + L) = c x) (m : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1), c (i * (L / ((n : ℝ) + 1))) * (m (finRotate (n + 1) i) - m i) = -∑ i : Fin (n + 1), (c (i * (L / ((n : ℝ) + 1))) - c (i * (L / ((n : ℝ) + 1)) - L / ((n : ℝ) + 1))) * m i := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have key : ∀ j : Fin (n + 1), c (((finRotate (n + 1) j : Fin (n + 1)) : ℝ) * (L / ((n : ℝ) + 1)) - L / ((n : ℝ) + 1)) = c (j * (L / ((n : ℝ) + 1))) := fun j => by
    by_cases hj : j = Fin.last n
    · rw [hj, finRotate_last, ← pc]
      congr 1
      rw [Fin.val_zero, Fin.val_last]; field_simp; push_cast; ring
    · have h1 : ((finRotate (n + 1) j : Fin (n + 1)) : ℕ) = j + 1 := by
        rw [coe_finRotate_of_ne_last hj]
      rw [h1]; push_cast; congr 1; ring
  have e1 : ∑ i : Fin (n + 1), c (i * (L / ((n : ℝ) + 1))) * m (finRotate (n + 1) i) = ∑ i : Fin (n + 1), c (i * (L / ((n : ℝ) + 1)) - L / ((n : ℝ) + 1)) * m i := by
    rw [← Equiv.sum_comp (finRotate (n + 1)) fun i => c (i * (L / ((n : ℝ) + 1)) - L / ((n : ℝ) + 1)) * m i]
    exact Finset.sum_congr rfl fun j _ => by rw [key]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, e1]; ring

theorem step_lin {c c' : ℝ → ℝ} (hc : ∀ x, HasDerivAt c (c' x) x) {x a e : ℝ} (ha : 0 ≤ a) (h : ∀ y ∈ Icc (x - a) x, |c' y - c' x| ≤ e) : |c x - c (x - a) - a * c' x| ≤ e * a := by
  have h1 := (convex_Icc (x - a) x).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y => c y - y * c' x) (f' := fun y => c' y - c' x) (C := e) (fun y _ => by
    have := (hc y).sub ((hasDerivAt_id y).mul_const (c' x))
    rw [one_mul] at this
    exact this.hasDerivWithinAt) (fun y hy => by rw [Real.norm_eq_abs]; exact h y hy) (show x - a ∈ Icc (x - a) x from ⟨le_rfl, by linarith⟩) (show x ∈ Icc (x - a) x from ⟨by linarith, le_rfl⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_sub_cancel, abs_of_nonneg ha] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1; ring

/-- A bound of the steps, whatever the number of points. -/
theorem steps_bound {f : ℂ → ℝ} {K : Set ℍ} (hf : SiteF f K) {L : ℝ} (hL : 0 < L) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ {B : ℝ} (h : ∀ i, Inv (tg i (siteU (N := n) f i)) B) (u : QU n 1), ‖embU n 1 u‖ = 1 →
    ∀ {c c' : ℝ → ℝ} {G E : ℝ}, (∀ x, HasDerivAt c (c' x) x) → (∀ x, c (x + L) = c x) → (∀ x ∈ Icc (-L) L, |c x| ≤ G ∧ |c' x| ≤ G) → ∑ i, ‖gapC n i u‖ ^ 2 ≤ E →
      |∑ i : Fin (n + 1), c (i * (L / ((n : ℝ) + 1))) * stq (h i) u| ≤ C * G * (1 + E) := by
  obtain ⟨C, hC, key⟩ := stq_near hf
  obtain ⟨B₀, hB₀, hb⟩ := hf.exists_bound
  refine ⟨L * B₀ + C, by positivity, fun n hn B h u hu c c' G E hc pc hG hE => ?_⟩
  have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨a, ha⟩ : ∃ a, a = L / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have haL : a ≤ L := by rw [ha]; exact div_le_self hL.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hna : ((n : ℝ) + 1) * a = L := by rw [ha]; field_simp
  have hsite : ∀ i : Fin (n + 1), (i : ℝ) * a ∈ Icc 0 L := fun i => by rw [ha]; exact site_mem hL i
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0 ⟨by linarith, hL.le⟩).1
  have hE0 : 0 ≤ E := (Finset.sum_nonneg fun _ _ => by positivity).trans hE
  have ab := abel (L := L) n pc fun i => mn f i (embU n 1 u)
  rw [← ha] at ab ⊢
  have e1 : ∑ i : Fin (n + 1), c (i * a) * stq (h i) u = ∑ i : Fin (n + 1), c (i * a) * (stq (h i) u - (mn f (finRotate (n + 1) i) (embU n 1 u) - mn f i (embU n 1 u))) + -∑ i : Fin (n + 1), (c (i * a) - c (i * a - a)) * mn f i (embU n 1 u) := by
    rw [← ab, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have b1 : |∑ i : Fin (n + 1), c (i * a) * (stq (h i) u - (mn f (finRotate (n + 1) i) (embU n 1 u) - mn f i (embU n 1 u)))| ≤ G * (C * E) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ i : Fin (n + 1), G * (C * ‖gapC n i u‖ ^ 2) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul (hG _ ⟨by linarith [(hsite i).1], (hsite i).2⟩).1 (key n hn i (h i) u) (abs_nonneg _) hG0
      _ = G * (C * ∑ i, ‖gapC n i u‖ ^ 2) := by rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by gcongr
  have b2 : |∑ i : Fin (n + 1), (c (i * a) - c (i * a - a)) * mn f i (embU n 1 u)| ≤ L * B₀ * G := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i : Fin (n + 1), |(c (i * a) - c (i * a - a)) * mn f i (embU n 1 u)| ≤ G * a * B₀ := fun i => by
      rw [abs_mul]
      refine mul_le_mul ?_ (abs_mn_le hf hB₀ hb i hu) (abs_nonneg _) (by positivity)
      have h1 := (convex_Icc (-L) L).norm_image_sub_le_of_norm_hasDerivWithin_le (fun y _ => (hc y).hasDerivWithinAt) (fun y hy => (by rw [Real.norm_eq_abs]; exact (hG y hy).2)) (show (i : ℝ) * a - a ∈ Icc (-L) L from ⟨by linarith [(hsite i).1], by linarith [(hsite i).2]⟩) (show (i : ℝ) * a ∈ Icc (-L) L from ⟨by linarith [(hsite i).1], (hsite i).2⟩)
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, sub_sub_cancel, abs_of_pos ha0] at h1
    refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hna]; push_cast; ring
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  have q1 : 0 ≤ C * G := by positivity
  have q2 : 0 ≤ L * B₀ * G * E := by positivity
  nlinarith

section limits

variable {L : ℝ} {w : ℝ → ℍ} {n : ℝ → ℕ} {u : ∀ ħ, QU (n ħ) 1} {E : ℝ}

/-- What is used of the states at one time. -/
structure AtTime (L : ℝ) (w : ℝ → ℍ) (n : ℝ → ℕ) (u : ∀ ħ, QU (n ħ) 1) (E : ℝ) : Prop where
  cont : Continuous w
  many : Tendsto n (𝓝[>] 0) atTop
  unit : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖embU (n ħ) 1 (u ħ)‖ = 1
  bonds : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ((n ħ : ℝ) + 1) * ∑ i, ‖gapC (n ħ) i (u ħ)‖ ^ 2 ≤ E
  fields : ∀ (v : ℕ) (h : Test L), Tendsto (fun ħ => ⟪embU (n ħ) 1 (u ħ), UnfoldedLattice.phaseU (smear L (fun _ => obsO) (n ħ) v h) (embU (n ħ) 1 (u ħ))⟫_ℂ) (𝓝[>] 0) (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (w θ) : ℝ) : ℂ) * Complex.I)))

/-- **The means of the observables along the circle.** -/
theorem AtTime.mean (H : AtTime L w n u E) (hL : 0 < L) {f : ℂ → ℝ} {K : Set ℍ} (hf : SiteF f K) {c : ℝ → ℝ} (hc : Continuous c) :
    Tendsto (fun ħ => L / ((n ħ : ℝ) + 1) * ∑ i : Fin (n ħ + 1), c (i * (L / ((n ħ : ℝ) + 1))) * mn f i (embU (n ħ) 1 (u ħ))) (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..L, c θ * tq f (w θ))) := by
  obtain ⟨B₀, hB₀, hb⟩ := hf.exists_bound
  exact mean_limit hL H.cont H.many H.unit (H.bonds.mono fun ħ h => ⟨u ħ, rfl, h⟩) H.fields (continuous_tq hf) (tq_inv f) (tq_bound hB₀ hb) hc

theorem AtTime.small (H : AtTime L w n u E) (hL : 0 < L) : Tendsto (fun ħ => L / ((n ħ : ℝ) + 1)) (𝓝[>] 0) (𝓝 0) := by
  have t : Tendsto (fun m : ℕ => L / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul L
    rw [mul_zero] at t
    exact t.congr fun m => mul_one_div _ _
  exact t.comp H.many

/-- **The steps against the gradients tend to `−∮ c' g(w)`.** -/
theorem AtTime.steps (H : AtTime L w n u E) (hL : 0 < L) {f : ℂ → ℝ} {K : Set ℍ} (hf : SiteF f K) {B : ℝ} (h : ∀ ħ i, Inv (tg i (siteU (N := n ħ) f i)) B) {c c' : ℝ → ℝ} (hc : ∀ x, HasDerivAt c (c' x) x) (hc' : Continuous c') (pc : ∀ x, c (x + L) = c x) :
    Tendsto (fun ħ => ∑ i : Fin (n ħ + 1), c (i * (L / ((n ħ : ℝ) + 1))) * stq (h ħ i) (u ħ)) (𝓝[>] 0) (𝓝 (-∫ θ in (0 : ℝ)..L, c' θ * tq f (w θ))) := by
  obtain ⟨C, hC, key⟩ := stq_near hf
  obtain ⟨B₀, hB₀, hb⟩ := hf.exists_bound
  have cc : Continuous c := continuous_iff_continuousAt.2 fun x => (hc x).continuousAt
  obtain ⟨G', hG'⟩ := (isCompact_Icc (a := -L) (b := L)).exists_bound_of_continuousOn cc.continuousOn
  have hm := (H.mean hL hf hc').neg
  suffices hd : Tendsto (fun ħ => (∑ i : Fin (n ħ + 1), c (i * (L / ((n ħ : ℝ) + 1))) * stq (h ħ i) (u ħ)) - -(L / ((n ħ : ℝ) + 1) * ∑ i : Fin (n ħ + 1), c' (i * (L / ((n ħ : ℝ) + 1))) * mn f i (embU (n ħ) 1 (u ħ)))) (𝓝[>] 0) (𝓝 0) by
    have := hd.add hm
    rw [zero_add] at this
    exact this.congr fun ħ => sub_add_cancel _ _
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-L) L) hc'.continuousOn
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = ε / (4 * (L * B₀ + 1)) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have heL : L * B₀ * e ≤ ε / 4 := by
    rw [he, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [mul_nonneg hL.le hB₀]
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.1 huc e he0
  have t2 : Tendsto (fun ħ => |G'| * C * |E| / L * (L / ((n ħ : ℝ) + 1))) (𝓝[>] 0) (𝓝 0) := by
    have := (H.small hL).const_mul (|G'| * C * |E| / L)
    rwa [mul_zero] at this
  filter_upwards [H.unit, H.bonds, (H.small hL).eventually (gt_mem_nhds hδ), H.many.eventually_ge_atTop 1, t2.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))] with ħ hu hE ha1 hn hsm
  have hnp : (0 : ℝ) < (n ħ : ℝ) + 1 := by positivity
  obtain ⟨a, ha⟩ : ∃ a, a = L / ((n ħ : ℝ) + 1) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have haL : a ≤ L := by rw [ha]; exact div_le_self hL.le (by linarith [Nat.cast_nonneg (α := ℝ) (n ħ)])
  have hna : ((n ħ : ℝ) + 1) * a = L := by rw [ha]; field_simp
  have hsite : ∀ i : Fin (n ħ + 1), (i : ℝ) * a ∈ Icc 0 L := fun i => by rw [ha]; exact site_mem hL i
  have ab := abel (L := L) (n ħ) pc fun i => mn f i (embU (n ħ) 1 (u ħ))
  rw [← ha] at ab ha1 hsm ⊢
  have e1 : (∑ i : Fin (n ħ + 1), c (i * a) * stq (h ħ i) (u ħ)) - -(a * ∑ i : Fin (n ħ + 1), c' (i * a) * mn f i (embU (n ħ) 1 (u ħ))) =
      ∑ i : Fin (n ħ + 1), c (i * a) * (stq (h ħ i) (u ħ) - (mn f (finRotate (n ħ + 1) i) (embU (n ħ) 1 (u ħ)) - mn f i (embU (n ħ) 1 (u ħ)))) - ∑ i : Fin (n ħ + 1), (c (i * a) - c (i * a - a) - a * c' (i * a)) * mn f i (embU (n ħ) 1 (u ħ)) := by
    have e2 : ∑ i : Fin (n ħ + 1), c (i * a) * stq (h ħ i) (u ħ) = ∑ i : Fin (n ħ + 1), c (i * a) * (stq (h ħ i) (u ħ) - (mn f (finRotate (n ħ + 1) i) (embU (n ħ) 1 (u ħ)) - mn f i (embU (n ħ) 1 (u ħ)))) + -∑ i : Fin (n ħ + 1), (c (i * a) - c (i * a - a)) * mn f i (embU (n ħ) 1 (u ħ)) := by
      rw [← ab, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e2, Finset.mul_sum]
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc]; ring
  have b1 : |∑ i : Fin (n ħ + 1), c (i * a) * (stq (h ħ i) (u ħ) - (mn f (finRotate (n ħ + 1) i) (embU (n ħ) 1 (u ħ)) - mn f i (embU (n ħ) 1 (u ħ))))| ≤ |G'| * C * |E| / L * a := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h3 : ∑ i, ‖gapC (n ħ) i (u ħ)‖ ^ 2 ≤ |E| / L * a := by
      have : ∑ i, ‖gapC (n ħ) i (u ħ)‖ ^ 2 ≤ |E| / ((n ħ : ℝ) + 1) := by rw [le_div_iff₀ hnp, mul_comm]; exact hE.trans (le_abs_self E)
      refine this.trans (le_of_eq ?_)
      rw [ha]; field_simp
    calc _ ≤ ∑ i : Fin (n ħ + 1), |G'| * (C * ‖gapC (n ħ) i (u ħ)‖ ^ 2) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul ((hG' _ ⟨by linarith [(hsite i).1], (hsite i).2⟩).trans (le_abs_self _)) (key (n ħ) hn i (h ħ i) (u ħ)) (abs_nonneg _) (abs_nonneg _)
      _ = |G'| * (C * ∑ i, ‖gapC (n ħ) i (u ħ)‖ ^ 2) := by rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ |G'| * (C * (|E| / L * a)) := by gcongr
      _ = _ := by ring
  have b2 : |∑ i : Fin (n ħ + 1), (c (i * a) - c (i * a - a) - a * c' (i * a)) * mn f i (embU (n ħ) 1 (u ħ))| ≤ L * B₀ * e := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i : Fin (n ħ + 1), |(c (i * a) - c (i * a - a) - a * c' (i * a)) * mn f i (embU (n ħ) 1 (u ħ))| ≤ e * a * B₀ := fun i => by
      rw [abs_mul]
      refine mul_le_mul (step_lin hc ha0.le fun y hy => ?_) (abs_mn_le hf hB₀ hb i hu) (abs_nonneg _) (by positivity)
      have h1 := hmod y ⟨by linarith [(hsite i).1, hy.1], hy.2.trans (hsite i).2⟩ (i * a) ⟨by linarith [(hsite i).1], (hsite i).2⟩ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
      rw [Real.dist_eq] at h1; exact h1.le
    refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hna]; push_cast; ring
  rw [dist_zero_right, Real.norm_eq_abs, e1]
  refine (abs_sub _ _).trans_lt ?_
  linarith

end limits

/-! ## The square with these sums -/

/-- The product of the gradients of two observables of one point, as an observable. -/
theorem gr_mul {χ : ℂ → ℝ} {K : Set ℍ} (hχ : SiteF χ K) (k l : Fin 3) {i : Fin (N + 1)} {B : ℝ} (hk : Inv (tg i (siteU (N := N) (fk χ k) i)) B) (hl : Inv (tg i (siteU (N := N) (fk χ l) i)) B) (z : Cf N) :
    ∑ b, (hk.gr i b z).re * (hl.gr i b z).re = tq (gsq χ k l) (z i) := by
  have hfk := siteF_fk hχ k
  have hfl := siteF_fk hχ l
  rcases tg_cases (j := i) hχ.sub z with ⟨g, hg⟩ | h0
  · have e0 : pol i (fun z => (tg i (siteU (fk χ k) i) z : ℂ)) (fun z => (tg i (siteU (fk χ l) i) z : ℂ)) z = pol i (fun z => (siteU (fk χ k) i z : ℂ)) (fun z => (siteU (fk χ l) i z : ℂ)) (g • z) := by
      rw [← pol_smul i (c2_site hfk.smooth i) (c2_site hfl.smooth i) g z, pol, pol]
      exact Finset.sum_congr rfl fun b _ => by rw [DD_congr (tg_nearC (U := siteU (fk χ k) i) hg), DD_congr (tg_nearC (U := siteU (fk χ l) i) hg)]
    have e1 : pol i (fun z => (tg i (siteU (fk χ k) i) z : ℂ)) (fun z => (tg i (siteU (fk χ l) i) z : ℂ)) z = ((∑ b, (hk.gr i b z).re * (hl.gr i b z).re : ℝ) : ℂ) := by
      rw [pol, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show DD (dir b) i (fun z => (tg i (siteU (fk χ k) i) z : ℂ)) z = hk.gr i b z from rfl, show DD (dir b) i (fun z => (tg i (siteU (fk χ l) i) z : ℂ)) z = hl.gr i b z from rfl, hk.gr_real i b z,
        gr_real' hfk hk b z, gr_real' hfl hl b z]
      push_cast; simp only [Complex.ofReal_re]
    have e2 : pol i (fun z => (siteU (fk χ k) i z : ℂ)) (fun z => (siteU (fk χ l) i z : ℂ)) (g • z) = ((gsq χ k l (g • z i : ℍ) : ℝ) : ℂ) := by
      rw [pol, gsq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [DD_site hfk.smooth, DD_site hfl.smooth, if_pos rfl, if_pos rfl, Complex.conj_ofReal]; push_cast; rfl
    rw [tq_of (g := g) hg]
    exact Complex.ofReal_injective (e1.symm.trans (e0.trans e2))
  · rw [tq_zero (siteF_gsq hχ k l) h0]
    refine Finset.sum_eq_zero fun b _ => ?_
    have : hk.gr i b z = 0 := by
      by_contra hne
      obtain ⟨-, g, -, h2⟩ := gr_ne i hfk hk hne
      exact h2 fun v => dS_off hfk (h0 g) v
    rw [this]; simp

/-- **The square, with the gradient of `∑ c_k g_k` for the field.** -/
theorem lower_at {χ : ℂ → ℝ} {K : Set ℍ} (hχ : SiteF χ K) {L ħ : ℝ} (hL : 0 < L) {n : ℕ} {B : ℝ} (hk : ∀ (i : Fin (n + 1)) (k : Fin 3), Inv (tg i (siteU (N := n) (fk χ k) i)) B) (lam μ : ℝ) (c : Fin 3 → Fin (n + 1) → ℝ) (u : QU n 1) :
    lam * (ħ * ∑ i, ∑ k, c k i * gcur (hk i k) u) + μ * ∑ i, ∑ k, c k i * stq (hk i k) u - L / ((n : ℝ) + 1) / 2 * ∑ i, ∑ k, ∑ l, c k i * c l i * mn (gsq χ k l) i (embU n 1 u) ≤
      lam ^ 2 * (kap L ħ n * ∑ i, ∑ b, ‖gradU i b u‖ ^ 2) + μ ^ 2 * (dens₀ L n * ∑ i, ‖gapC n i u‖ ^ 2) + lam * μ * (ħ * (((n : ℝ) + 1) / L) * momU u) := by
  obtain ⟨y, hy⟩ : ∃ y : Fin (n + 1) → Fin 3 → Bool → HU n, y = fun i k b => bmul ((hk i k).gr i b) B ((hk i k).grad i b) (embU n 1 u) := ⟨_, rfl⟩
  have h := square (ħ := ħ) hL lam μ u fun i b => ∑ k, (c k i : ℂ) • y i k b
  refine le_trans (le_of_eq ?_) h
  have e1 : ∀ i, ∑ k, c k i * gcur (hk i k) u = ∑ b, (⟪∑ k, (c k i : ℂ) • y i k b, gradU i b u⟫_ℂ).im := fun i => by
    have : ∀ b, (⟪∑ k, (c k i : ℂ) • y i k b, gradU i b u⟫_ℂ).im = ∑ k, c k i * (⟪y i k b, gradU i b u⟫_ℂ).im := fun b => by
      rw [sum_inner, Complex.im_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_left, Complex.conj_ofReal, Complex.im_ofReal_mul]
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gcur_site (siteF_fk hχ k), Finset.mul_sum, hy]
  have e2 : ∀ i, ∑ k, c k i * stq (hk i k) u = ∑ b, (⟪stepU i b u, ∑ k, (c k i : ℂ) • y i k b⟫_ℂ).re := fun i => by
    have : ∀ b, (⟪stepU i b u, ∑ k, (c k i : ℂ) • y i k b⟫_ℂ).re = ∑ k, c k i * (⟪stepU i b u, y i k b⟫_ℂ).re := fun b => by
      rw [inner_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_right, Complex.re_ofReal_mul]
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [stq, Finset.mul_sum, hy]
  have e3 : ∀ i, ∑ k, ∑ l, c k i * c l i * mn (gsq χ k l) i (embU n 1 u) = ∑ b, ‖∑ k, (c k i : ℂ) • y i k b‖ ^ 2 := fun i => by
    have ae : ∀ b, (∑ k, (c k i : ℂ) • y i k b : HU n) =ᵐ[muU n] fun z => ((∑ k, c k i * ((hk i k).gr i b z).re : ℝ) : ℂ) * embU n 1 u z := fun b => by
      have a1 : ∀ k, (((c k i : ℂ) • y i k b : HU n) : Cf n → ℂ) =ᵐ[muU n] fun z => (c k i : ℂ) * (((hk i k).gr i b z).re : ℂ) * embU n 1 u z := fun k => by
        filter_upwards [Lp.coeFn_smul (c k i : ℂ) (y i k b), bmul_ae ((hk i k).gr i b) ((hk i k).grad i b) (embU n 1 u)] with z p q
        rw [p, Pi.smul_apply, smul_eq_mul, show y i k b z = (hk i k).gr i b z * embU n 1 u z by rw [hy]; exact q, gr_real' (siteF_fk hχ k) (hk i k) b z, Complex.ofReal_re]; ring
      filter_upwards [Lp.coeFn_finsetSum Finset.univ fun k => (c k i : ℂ) • y i k b, ae_all_iff.2 a1] with z p q
      rw [p, Finset.sum_apply, Finset.sum_congr rfl fun k _ => q k, ← Finset.sum_mul]; push_cast; rfl
    have i1 := fun b => (sq_ae (ae b)).1
    rw [Finset.sum_congr rfl fun b _ => (sq_ae (ae b)).2, ← integral_finsetSum _ fun b _ => i1 b]
    obtain ⟨B₀, hB₀⟩ : ∃ B₀ : Fin 3 → Fin 3 → ℝ, ∀ k l, 0 ≤ B₀ k l ∧ ∀ z : ℍ, |gsq χ k l z| ≤ B₀ k l := by
      have := fun k l => (siteF_gsq hχ k l).exists_bound
      choose B₀ h1 using this
      exact ⟨B₀, h1⟩
    have i2 : ∀ k l, Integrable (fun z : Cf n => tq (gsq χ k l) (z i) * ‖embU n 1 u z‖ ^ 2) (muU n) := fun k l => int_obs (continuous_tq (siteF_gsq hχ k l)) (tq_bound (hB₀ k l).1 (hB₀ k l).2) _ i
    simp only [mn, ← integral_const_mul]
    rw [Finset.sum_congr rfl fun k _ => (integral_finsetSum _ fun l _ => (i2 k l).const_mul _).symm, ← integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (i2 k l).const_mul _]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have e4 : ∀ k l, tq (gsq χ k l) (z i) = ∑ b, ((hk i k).gr i b z).re * ((hk i l).gr i b z).re := fun k l => (gr_mul hχ k l (hk i k) (hk i l) z).symm
    simp only [e4, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, Fintype.sum_bool]
    ring
  simp only [e1, e2, e3]

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.AtTime.steps
#print axioms RH.GravityLaw.UnfoldedOnly.lower_at
