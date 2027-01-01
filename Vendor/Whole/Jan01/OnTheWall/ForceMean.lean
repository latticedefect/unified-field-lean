import Vendor.Whole.Jan01.OnTheWall.Cost

/-!
# The force on the current is the mean of the observable, tested with the second derivative

Eleventh file on universes that lie on a wall.

* `pls_rot`, `tst`: a test function on the lattice, its differences and second differences.
* `GG_parts`: summation by parts.
* **`w_force`**: the force tested with `h` is `−e^{−2t} ∑ a h''(θ_j) ⟨log|z_j − c|⟩`, up to `e₀ + 1/(n + 1)` and what is far.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.OnTheWall

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow RH.GravityLaw.UnfoldedOnly
open RH.GravityLaw.EinsteinLimit (dens₀ test_lip)
open RH.GravityLaw.RootIILimit (test_bound)

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real

variable {L : ℝ}

theorem pls_rot (hL : 0 < L) {n : ℕ} (j : Fin (n + 1)) {g : ℝ → ℝ} (hg : Function.Periodic g L) (y : ℝ) : g (pls L n (finRotate (n + 1) j) + y) = g (pls L n j + L / ((n : ℝ) + 1) + y) := by
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  by_cases h : j = Fin.last n
  · have e1 : pls L n (finRotate (n + 1) j) = 0 := by rw [h, finRotate_last, pls]; simp
    have e2 : pls L n j + L / ((n : ℝ) + 1) = L := by rw [h, pls, Fin.val_last]; field_simp
    rw [e1, e2, zero_add, add_comm L y, hg]
  · have e1 : pls L n (finRotate (n + 1) j) = pls L n j + L / ((n : ℝ) + 1) := by rw [pls, pls, coe_finRotate_of_ne_last h]; push_cast; ring
    rw [e1]

/-- **A test function on the lattice.** -/
theorem tst (hL : 0 < L) (h : Test L) : ∃ H : ℝ, 0 ≤ H ∧ (∀ x, |h.1 x| ≤ H) ∧ (∀ x, |(Test.D (Test.D h)).1 x| ≤ H) ∧ ∀ (n : ℕ) (j : Fin (n + 1)),
    |h.1 (pls L n (finRotate (n + 1) j)) - h.1 (pls L n j)| ≤ L / ((n : ℝ) + 1) * H ∧
      |h.1 (pls L n (finRotate (n + 1) j)) - 2 * h.1 (pls L n j) + h.1 (pls L n ((finRotate (n + 1)).symm j)) - (L / ((n : ℝ) + 1)) ^ 2 * (Test.D (Test.D h)).1 (pls L n j)| ≤ (L / ((n : ℝ) + 1)) ^ 3 * H := by
  obtain ⟨H₀, p0, b0⟩ := test_bound hL h
  obtain ⟨H₁, p1, b1⟩ := test_bound hL (Test.D h)
  obtain ⟨H₂, p2, b2⟩ := test_bound hL (Test.D (Test.D h))
  obtain ⟨H₃, p3, b3⟩ := test_bound hL (Test.D (Test.D (Test.D h)))
  refine ⟨H₀ + H₁ + H₂ + 2 * H₃, by positivity, fun x => (b0 x).trans (by linarith), fun x => (b2 x).trans (by linarith), fun n j => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = L / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  have e1 : h.1 (pls L n (finRotate (n + 1) j)) = h.1 (pls L n j + a) := by have := pls_rot hL j h.2.2 0; rwa [add_zero, add_zero, ← ha] at this
  have e2 : h.1 (pls L n ((finRotate (n + 1)).symm j)) = h.1 (pls L n j - a) := by
    have := pls_rot hL ((finRotate (n + 1)).symm j) h.2.2 (-a)
    rw [Equiv.apply_symm_apply, ← ha, add_neg_cancel_right] at this
    rw [← this]; ring_nf
  rw [← ha, e1, e2]
  obtain ⟨x, hx⟩ : ∃ x, x = pls L n j := ⟨_, rfl⟩
  rw [← hx]
  constructor
  · have := test_lip h b1 x (x + a)
    rw [add_sub_cancel_left, abs_of_pos a0] at this
    refine this.trans ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) a0.le
  · -- the second difference
    obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = fun s => h.1 (x + s) + h.1 (x - s) - 2 * h.1 x - s ^ 2 * (Test.D (Test.D h)).1 x := ⟨_, rfl⟩
    have d1 : ∀ s, HasDerivAt ψ ((Test.D h).1 (x + s) - (Test.D h).1 (x - s) - 2 * s * (Test.D (Test.D h)).1 x) s := fun s => by
      have a1 := (Test.hasDerivAt h (x + s)).comp s ((hasDerivAt_id s).const_add x)
      have a2 := (Test.hasDerivAt h (x - s)).comp s ((hasDerivAt_id s).const_sub x)
      have a3 := (hasDerivAt_pow 2 s).mul_const ((Test.D (Test.D h)).1 x)
      rw [hψ]
      refine (((a1.add a2).sub_const (2 * h.1 x)).sub a3).congr_deriv ?_
      simp; ring
    have d2 : ∀ s ∈ Icc (0 : ℝ) a, |(Test.D h).1 (x + s) - (Test.D h).1 (x - s) - 2 * s * (Test.D (Test.D h)).1 x| ≤ 2 * a ^ 2 * H₃ := fun s hs => by
      obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun s => (Test.D h).1 (x + s) - (Test.D h).1 (x - s) - 2 * s * (Test.D (Test.D h)).1 x := ⟨_, rfl⟩
      have c1 : ∀ r, HasDerivAt φ ((Test.D (Test.D h)).1 (x + r) + (Test.D (Test.D h)).1 (x - r) - 2 * (Test.D (Test.D h)).1 x) r := fun r => by
        have a1 := (Test.hasDerivAt (Test.D h) (x + r)).comp r ((hasDerivAt_id r).const_add x)
        have a2 := (Test.hasDerivAt (Test.D h) (x - r)).comp r ((hasDerivAt_id r).const_sub x)
        have a3 := ((hasDerivAt_id r).const_mul 2).mul_const ((Test.D (Test.D h)).1 x)
        rw [hφ]
        refine ((a1.sub a2).sub a3).congr_deriv ?_
        simp
      have c2 : ∀ r ∈ Icc (0 : ℝ) a, ‖(Test.D (Test.D h)).1 (x + r) + (Test.D (Test.D h)).1 (x - r) - 2 * (Test.D (Test.D h)).1 x‖ ≤ 2 * a * H₃ := fun r hr => by
        have k1 := test_lip (Test.D (Test.D h)) b3 x (x + r)
        have k2 := test_lip (Test.D (Test.D h)) b3 x (x - r)
        rw [add_sub_cancel_left, abs_of_nonneg hr.1] at k1
        rw [show x - r - x = -r by ring, abs_neg, abs_of_nonneg hr.1] at k2
        have k3 : (Test.D (Test.D h)).1 (x + r) + (Test.D (Test.D h)).1 (x - r) - 2 * (Test.D (Test.D h)).1 x = ((Test.D (Test.D h)).1 (x + r) - (Test.D (Test.D h)).1 x) + ((Test.D (Test.D h)).1 (x - r) - (Test.D (Test.D h)).1 x) := by ring
        rw [k3, Real.norm_eq_abs]
        have k4 := (abs_add_le _ _).trans (add_le_add k1 k2)
        have k5 := mul_le_mul_of_nonneg_left hr.2 p3
        linarith
      have c3 := (convex_Icc (0 : ℝ) a).norm_image_sub_le_of_norm_hasDerivWithin_le (fun r _ => (c1 r).hasDerivWithinAt) c2 (left_mem_Icc.2 a0.le) hs
      have c4 : φ 0 = 0 := by rw [hφ]; simp
      rw [c4, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_of_nonneg hs.1, hφ] at c3
      refine c3.trans ?_
      have := mul_le_mul_of_nonneg_left hs.2 (show 0 ≤ 2 * a * H₃ by positivity)
      linarith
    have c3 := (convex_Icc (0 : ℝ) a).norm_image_sub_le_of_norm_hasDerivWithin_le (fun r _ => (d1 r).hasDerivWithinAt) (fun r hr => by rw [Real.norm_eq_abs]; exact d2 r hr) (left_mem_Icc.2 a0.le) (right_mem_Icc.2 a0.le)
    have c4 : ψ 0 = 0 := by rw [hψ]; simp only [add_zero, sub_zero]; ring
    rw [c4, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_of_nonneg a0.le, hψ] at c3
    have e3 : h.1 (x + a) - 2 * h.1 x + h.1 (x - a) - a ^ 2 * (Test.D (Test.D h)).1 x = h.1 (x + a) + h.1 (x - a) - 2 * h.1 x - a ^ 2 * (Test.D (Test.D h)).1 x := by ring
    rw [e3]
    refine c3.trans ?_
    have : 0 ≤ a ^ 3 * (H₀ + H₁ + H₂) := by positivity
    nlinarith

/-- Summation by parts round the circle. -/
theorem GG_parts {N : ℕ} (f : ℍ → ℝ) (a : Fin (N + 1) → ℝ) (z : Cf N) : GG f a z = -∑ i, 2 * (a (finRotate (N + 1) i) - 2 * a i + a ((finRotate (N + 1)).symm i)) * f (z i) := by
  have e1 := Equiv.sum_comp (finRotate (N + 1)) fun i => 2 * (a i - a ((finRotate (N + 1)).symm i)) * f (z i)
  simp only [Equiv.symm_apply_apply] at e1
  rw [GG, ← Finset.sum_neg_distrib]
  have e2 : ∑ i, (a (finRotate (N + 1) i) - a i) * (2 * (f (z (finRotate (N + 1) i)) - f (z i))) = ∑ i, 2 * (a (finRotate (N + 1) i) - a i) * f (z (finRotate (N + 1) i)) - ∑ i, 2 * (a (finRotate (N + 1) i) - a i) * f (z i) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e2, e1, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem ps_int {n : ℕ} {φ : Cf n → ℝ} {B : ℝ} (h : Inv φ B) (u : QU n 1) : Integrable (fun z => φ z * ‖embU n 1 u z‖ ^ 2) (muU n) ∧ ps h u = ∫ z, φ z * ‖embU n 1 u z‖ ^ 2 ∂muU n := by
  refine ⟨(integrable_sq (embU n 1 u)).bdd_mul (c := B) (((Complex.continuous_re.comp h.smooth.c1.continuous).congr fun z => Complex.ofReal_re _).aestronglyMeasurable) (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact h.bd z), ?_⟩
  rw [ps, inner_bmul]
  have e : ∫ z, h.fn z * ((‖embU n 1 u z‖ ^ 2 : ℝ) : ℂ) ∂muU n = ((∫ z, φ z * ‖embU n 1 u z‖ ^ 2 ∂muU n : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; exact integral_congr_ae (ae_of_all _ fun z => (Complex.ofReal_mul _ _).symm)
  rw [e, Complex.ofReal_re]

theorem gap_sum {n : ℕ} (z : Cf n) : ∑ i, gap i z ≤ (1 + ((n : ℝ) + 1) * coupling z) / 2 := by
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : ∀ i, gap i z ≤ (1 / ((n : ℝ) + 1) + ((n : ℝ) + 1) * gap i z ^ 2) / 2 := fun i => by
    have h2 := sq_nonneg (((n : ℝ) + 1) * gap i z - 1)
    have h3 : 0 ≤ (((n : ℝ) + 1) * gap i z - 1) ^ 2 / ((n : ℝ) + 1) := by positivity
    have e : (((n : ℝ) + 1) * gap i z - 1) ^ 2 / ((n : ℝ) + 1) = ((n : ℝ) + 1) * gap i z ^ 2 - 2 * gap i z + 1 / ((n : ℝ) + 1) := by field_simp; ring
    linarith
  refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, coupling]
  push_cast; field_simp

section force

variable {c : ℝ} {σ : W} {D : Set ℍ} {χ χ₂ η : ℂ → ℝ} {K K₂ K₃ K' : Set ℍ} {s₀ C : ℝ} {U₁ U₃ : Set ℂ} (S : Sit c σ D χ χ₂ η K K₂ K₃ s₀ C K' U₁ U₃)
include S

set_option maxHeartbeats 1600000 in
/-- **The force is the mean of the observable, tested with the second derivative.** -/
theorem w_force (hL : 0 < L) (h : Test L) {B Bf : ℝ} (X₀ E : ℝ) (hX₀ : 0 ≤ X₀) (hE : 0 ≤ E) (hBf : 0 ≤ Bf) : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ {n : ℕ} {ħ t : ℝ} {ϑ : Cf n → ℝ} {Bϑ : ℝ} {hϑ : Far ϑ Bϑ} {u p : QU n 1} {f ν e₀ : ℝ} {Sn : Set ℍ} (hj : ∀ j : Fin (n + 1), Inv (fun z : Cf n => rt D χ (z j)) B)
    (hk : ∀ j : Fin (n + 1), Inv (fun z : Cf n => fO c D η (z j)) Bf), 1 ≤ n → 0 < ħ → Real.exp (-2 * t) ≤ X₀ → SnU L ħ n t hϑ u p E f ν → 0 ≤ e₀ → Sn ⊆ Near c D η U₁ e₀ → (∀ p ∈ Sn, ∀ q ∈ Sn, dist p q ≤ 1) →
    (∀ z, ϑ z ≠ 1 → ∃ g : W, ∀ i, (h.1 (pls L n i) ≠ 0 ∨ h.1 (pls L n (finRotate (n + 1) i)) ≠ 0) → g • z i ∈ Sn ∧ g • z (finRotate (n + 1) i) ∈ Sn) →
      |∑ j, h.1 (pls L n j) * (kap L ħ n * (epl ħ t * wq (wV S.ct j) _ (wV_le S.ct j) ((hj j).mulQ u))) + Real.exp (-2 * t) * (L / ((n : ℝ) + 1) * ∑ j, (Test.D (Test.D h)).1 (pls L n j) * ps (hk j) u)| ≤ Q * (e₀ + 1 / ((n : ℝ) + 1) + f) := by
  obtain ⟨H, hH, b0, b2, df⟩ := tst hL h
  obtain ⟨A, hA, bd⟩ := force_bd S.ct S.cχ S.cη
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 4 * L * H + H * (1 + 2 * L) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = H * A + H * A * (1 + 2 * L) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  refine ⟨P * (X₀ + E) + R * (X₀ + 1) + X₀ * (L ^ 2 * H * Bf), by positivity, fun {n ħ t ϑ Bϑ hϑ u p f ν e₀ Sn} hj hk hn hħ hX hS he₀ hSn hS2 near => ?_⟩
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨a, ha⟩ : ∃ a, a = L / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  have hnL : ((n : ℝ) + 1) * a = L := by rw [ha]; field_simp
  obtain ⟨d, hd⟩ : ∃ d, d = dens₀ L n := ⟨_, rfl⟩
  have da : d * a = 1 / 2 := by rw [hd, ha, dens₀]; field_simp
  have d0 : 0 < d := by rw [hd]; exact dens_pos hL n
  have dn : ((n : ℝ) + 1) = 2 * L * d := by rw [hd, dens₀]; field_simp
  obtain ⟨i1, e1⟩ := force_int S.ct hn hj (fun j => h.1 (pls L n j)) u
  have iu := integrable_sq (embU n 1 u)
  obtain ⟨iV, eV⟩ := int_coupling u
  have f0 : 0 ≤ f := (sq_nonneg _).trans hS.far
  obtain ⟨x, hx⟩ : ∃ x, x = Real.exp (-2 * t) := ⟨_, rfl⟩
  have x0 : 0 < x := hx ▸ Real.exp_pos _
  rw [← hx] at hX ⊢
  -- the near part of the force, by parts
  obtain ⟨g, hg⟩ : ∃ g : Cf n → ℝ, g = fun z => GG (fO c D η) (fun j => h.1 (pls L n j)) z := ⟨_, rfl⟩
  have gp : (fun z => g z * ‖embU n 1 u z‖ ^ 2) = fun z => -∑ i, 2 * (h.1 (pls L n (finRotate (n + 1) i)) - 2 * h.1 (pls L n i) + h.1 (pls L n ((finRotate (n + 1)).symm i))) * (fO c D η (z i) * ‖embU n 1 u z‖ ^ 2) := funext fun z => by
    rw [hg]; simp only; rw [GG_parts, neg_mul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have ig : Integrable (fun z => g z * ‖embU n 1 u z‖ ^ 2) (muU n) := by rw [gp]; exact (integrable_finsetSum _ fun i _ => ((ps_int (hk i) u).1.const_mul _)).neg
  have eg : ∫ z, g z * ‖embU n 1 u z‖ ^ 2 ∂muU n = -∑ i, 2 * (h.1 (pls L n (finRotate (n + 1) i)) - 2 * h.1 (pls L n i) + h.1 (pls L n ((finRotate (n + 1)).symm i))) * ps (hk i) u := by
    rw [gp, integral_neg, integral_finsetSum _ fun i _ => ((ps_int (hk i) u).1.const_mul _)]
    congr 1; exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, (ps_int (hk i) u).2]
  have psb : ∀ i, |ps (hk i) u| ≤ Bf := fun i => by
    have h1 := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (embU n 1 u) (bmul (hk i).fn Bf (hk i).fn_le (embU n 1 u)))
    have h2 : ‖bmul (hk i).fn Bf (hk i).fn_le (embU n 1 u)‖ ≤ Bf := (norm_bmul_le _ _ _).trans (mul_le_of_le_one_right hBf hS.unit)
    exact h1.trans ((mul_le_mul hS.unit h2 (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
  have r1 : |d * ∫ z, g z * ‖embU n 1 u z‖ ^ 2 ∂muU n + a * ∑ j, (Test.D (Test.D h)).1 (pls L n j) * ps (hk j) u| ≤ L ^ 2 * H * Bf * (1 / ((n : ℝ) + 1)) := by
    have e2 : d * ∫ z, g z * ‖embU n 1 u z‖ ^ 2 ∂muU n + a * ∑ j, (Test.D (Test.D h)).1 (pls L n j) * ps (hk j) u =
        ∑ i, (-(2 * d)) * ((h.1 (pls L n (finRotate (n + 1) i)) - 2 * h.1 (pls L n i) + h.1 (pls L n ((finRotate (n + 1)).symm i)) - a ^ 2 * (Test.D (Test.D h)).1 (pls L n i)) * ps (hk i) u) := by
      rw [eg, mul_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (-(2 * a * (Test.D (Test.D h)).1 (pls L n i) * ps (hk i) u)) * da
    rw [e2]
    have e3 : ∀ i, |(-(2 * d)) * ((h.1 (pls L n (finRotate (n + 1) i)) - 2 * h.1 (pls L n i) + h.1 (pls L n ((finRotate (n + 1)).symm i)) - a ^ 2 * (Test.D (Test.D h)).1 (pls L n i)) * ps (hk i) u)| ≤ 2 * d * (a ^ 3 * H * Bf) := fun i => by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * d), abs_mul]
      have := (df n i).2
      rw [← ha] at this
      exact mul_le_mul_of_nonneg_left (mul_le_mul this (psb i) (abs_nonneg _) (by positivity)) (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => e3 i).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have e4 : 1 / ((n : ℝ) + 1) = a / L := by rw [ha]; field_simp
    rw [e4]
    calc ((n : ℝ) + 1) * (2 * d * (a ^ 3 * H * Bf)) = (((n : ℝ) + 1) * a) * (2 * (d * a)) * a * H * Bf := by ring
      _ = L ^ 2 * H * Bf * (a / L) := by rw [hnL, da]; field_simp
  -- the pointwise bound
  have pt : ∀ z, |d * (FF c D χ (fun j => h.1 (pls L n j)) z - g z)| ≤ P * (e₀ + 1 / ((n : ℝ) + 1)) * (1 + d * coupling z) + R * (ϑ z ^ 2 * (1 + d * coupling z)) := fun z => by
    have k := bd n e₀ Sn ϑ (fun j => h.1 (pls L n j)) H (a * H) he₀ hH (by positivity) (fun v hv => (hSn hv).1) (fun v hv => ⟨S.cχ.one _ (hSn hv).2.1, (hSn hv).2.2.1, (hSn hv).2.2.2⟩) hS2 (fun j => b0 _) (fun i => by have := (df n i).1; rwa [← ha] at this) near z
    have V0 := coupling_nn z
    have gs := gap_sum z
    rw [dn] at gs
    have G0 : 0 ≤ ∑ i, gap i z := Finset.sum_nonneg fun i _ => dist_nonneg
    rw [abs_mul, abs_of_pos d0]
    have k' := k
    rw [show GG (rt D fun z => η z * lgp c z) (fun j => h.1 (pls L n j)) z = g z by rw [hg]; rfl] at k'
    refine (mul_le_mul_of_nonneg_left k' d0.le).trans ?_
    have ϑ2 := sq_nonneg (ϑ z)
    have e5 : d * (a * H * (4 * coupling z + 2 * e₀ * ∑ i, gap i z) + ϑ z ^ 2 * (H * A * coupling z + a * H * (A * ∑ i, gap i z))) =
        2 * H * coupling z + H * e₀ * ∑ i, gap i z + ϑ z ^ 2 * (H * A * (d * coupling z) + H * A / 2 * ∑ i, gap i z) := by
      linear_combination (H * (4 * coupling z + 2 * e₀ * ∑ i, gap i z) + ϑ z ^ 2 * (H * (A * ∑ i, gap i z))) * da
    rw [e5]
    obtain ⟨y, hy⟩ : ∃ y, y = d * coupling z := ⟨_, rfl⟩
    have y0 : 0 ≤ y := by rw [hy]; positivity
    obtain ⟨s, hs⟩ : ∃ s, s = ∑ i, gap i z := ⟨_, rfl⟩
    obtain ⟨m, hmm⟩ : ∃ m, m = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
    have m0 : 0 ≤ m := by rw [hmm]; positivity
    have cV : coupling z = 2 * L * m * y := by rw [hmm, dn, hy]; field_simp
    rw [← hs] at gs G0 ⊢
    rw [show 2 * L * d * coupling z = 2 * L * y by rw [hy]; ring] at gs
    rw [← hy, cV, ← hmm]
    have s1 : s ≤ (1 + 2 * L) * (1 + y) := by nlinarith [mul_nonneg hL.le y0]
    have t1 : H * e₀ * s ≤ H * e₀ * ((1 + 2 * L) * (1 + y)) := mul_le_mul_of_nonneg_left s1 (by positivity)
    have t2 : ϑ z ^ 2 * (H * A * y + H * A / 2 * s) ≤ ϑ z ^ 2 * (R * (1 + y)) := by
      refine mul_le_mul_of_nonneg_left ?_ ϑ2
      have := mul_le_mul_of_nonneg_left s1 (show 0 ≤ H * A / 2 by positivity)
      have q1 : 0 ≤ H * A := by positivity
      have q2 : 0 ≤ H * A * ((1 + 2 * L) * (1 + y)) := by positivity
      rw [hR]; nlinarith
    have t3 : 2 * H * (2 * L * m * y) ≤ 4 * L * H * m * (1 + y) := by
      have : 0 ≤ 4 * L * H * m := by positivity
      nlinarith
    have t4 : 0 ≤ 4 * L * H * e₀ * (1 + y) := by positivity
    have t5 : 0 ≤ H * (1 + 2 * L) * m * (1 + y) := by positivity
    have e6 : P * (e₀ + m) * (1 + y) = 4 * L * H * m * (1 + y) + H * e₀ * ((1 + 2 * L) * (1 + y)) + 4 * L * H * e₀ * (1 + y) + H * (1 + 2 * L) * m * (1 + y) := by rw [hP]; ring
    rw [e6]; linarith
  -- the integral of the bound
  have iϑ : Integrable (fun z => ϑ z ^ 2 * ‖embU n 1 u z‖ ^ 2) (muU n) ∧ ∫ z, ϑ z ^ 2 * ‖embU n 1 u z‖ ^ 2 ∂muU n ≤ f := by
    have e7 : (fun z => ‖hϑ.cut (embU n 1 u) z‖ ^ 2) =ᵐ[muU n] fun z => ϑ z ^ 2 * ‖embU n 1 u z‖ ^ 2 := (hϑ.cut_ae (embU n 1 u)).mono fun z hz => by
      simp only [hz, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    refine ⟨(integrable_sq _).congr e7, ?_⟩
    rw [← integral_congr_ae e7, ← norm_sq_ae (EventuallyEq.refl _ _)]; exact hS.far
  have iϑV : Integrable (fun z => ϑ z ^ 2 * (coupling z * ‖embU n 1 u z‖ ^ 2)) (muU n) ∧ ∫ z, ϑ z ^ 2 * (coupling z * ‖embU n 1 u z‖ ^ 2) ∂muU n = ∑ i, ‖hϑ.cut (gapC n i u)‖ ^ 2 := by
    have e8 : ∀ i, (fun z => ‖hϑ.cut (gapC n i u) z‖ ^ 2) =ᵐ[muU n] fun z => ϑ z ^ 2 * (gap i z ^ 2 * ‖embU n 1 u z‖ ^ 2) := fun i => by
      filter_upwards [hϑ.cut_ae (gapC n i u), gapC_ae i u] with z hz hz'
      simp only [hz, hz', norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    have e9 : (fun z => ϑ z ^ 2 * (coupling z * ‖embU n 1 u z‖ ^ 2)) = fun z => ∑ i, ϑ z ^ 2 * (gap i z ^ 2 * ‖embU n 1 u z‖ ^ 2) := funext fun z => by rw [coupling, Finset.sum_mul, Finset.mul_sum]
    have i8 := fun i => (integrable_sq (hϑ.cut (gapC n i u))).congr (e8 i)
    rw [e9]
    refine ⟨integrable_finsetSum _ fun i _ => i8 i, ?_⟩
    rw [integral_finsetSum _ fun i _ => i8 i]
    exact Finset.sum_congr rfl fun i _ => by rw [← integral_congr_ae (e8 i), ← norm_sq_ae (EventuallyEq.refl _ _)]
  have nu : ∫ z, ‖embU n 1 u z‖ ^ 2 ∂muU n ≤ 1 := by rw [← norm_sq_ae (EventuallyEq.refl _ _)]; exact pow_le_one₀ (norm_nonneg _) hS.unit
  have nuϑ : 0 ≤ ∫ z, ϑ z ^ 2 * ‖embU n 1 u z‖ ^ 2 ∂muU n := integral_nonneg fun z => by positivity
  have r2 : x * |d * ∫ z, (FF c D χ (fun j => h.1 (pls L n j)) z - g z) * ‖embU n 1 u z‖ ^ 2 ∂muU n| ≤ P * (e₀ + 1 / ((n : ℝ) + 1)) * (X₀ + E) + R * ((X₀ + 1) * f) := by
    have h1 : |d * ∫ z, (FF c D χ (fun j => h.1 (pls L n j)) z - g z) * ‖embU n 1 u z‖ ^ 2 ∂muU n| ≤
        ∫ z, (P * (e₀ + 1 / ((n : ℝ) + 1)) * (‖embU n 1 u z‖ ^ 2 + d * (coupling z * ‖embU n 1 u z‖ ^ 2)) + R * (ϑ z ^ 2 * ‖embU n 1 u z‖ ^ 2 + d * (ϑ z ^ 2 * (coupling z * ‖embU n 1 u z‖ ^ 2)))) ∂muU n := by
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (((iu.add (iV.const_mul d)).const_mul _).add ((iϑ.1.add (iϑV.1.const_mul d)).const_mul R)) (ae_of_all _ fun z => ?_)
      have q0 : 0 ≤ ‖embU n 1 u z‖ ^ 2 := by positivity
      rw [← mul_assoc, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg q0]
      refine (mul_le_mul_of_nonneg_right (pt z) q0).trans (le_of_eq (by ring))
    have jc1 := (iu.add (iV.const_mul d)).const_mul (P * (e₀ + 1 / ((n : ℝ) + 1)))
    have jc2 := (iϑ.1.add (iϑV.1.const_mul d)).const_mul R
    have h2 : ∫ z, (P * (e₀ + 1 / ((n : ℝ) + 1)) * (‖embU n 1 u z‖ ^ 2 + d * (coupling z * ‖embU n 1 u z‖ ^ 2)) + R * (ϑ z ^ 2 * ‖embU n 1 u z‖ ^ 2 + d * (ϑ z ^ 2 * (coupling z * ‖embU n 1 u z‖ ^ 2)))) ∂muU n =
        P * (e₀ + 1 / ((n : ℝ) + 1)) * (∫ z, ‖embU n 1 u z‖ ^ 2 ∂muU n + d * ∑ i, ‖gapC n i u‖ ^ 2) + R * (∫ z, ϑ z ^ 2 * ‖embU n 1 u z‖ ^ 2 ∂muU n + d * ∑ i, ‖hϑ.cut (gapC n i u)‖ ^ 2) := by
      refine (integral_add jc1 jc2).trans ?_
      congr 1
      · refine (integral_const_mul _ _).trans (congrArg _ ((integral_add iu (iV.const_mul d)).trans ?_))
        rw [integral_const_mul, eV]
      · refine (integral_const_mul _ _).trans (congrArg _ ((integral_add iϑ.1 (iϑV.1.const_mul d)).trans ?_))
        rw [integral_const_mul, iϑV.2]
    rw [h2] at h1
    refine (mul_le_mul_of_nonneg_left h1 x0.le).trans ?_
    have p1 := hS.pot
    have p2 := hS.fpot
    rw [← hx, ← hd] at p1 p2
    have q1 : x * (∫ z, ‖embU n 1 u z‖ ^ 2 ∂muU n + d * ∑ i, ‖gapC n i u‖ ^ 2) ≤ X₀ + E := by
      have := mul_le_mul hX nu (integral_nonneg fun z => by positivity) hX₀
      linarith
    have q2 : x * (∫ z, ϑ z ^ 2 * ‖embU n 1 u z‖ ^ 2 ∂muU n + d * ∑ i, ‖hϑ.cut (gapC n i u)‖ ^ 2) ≤ (X₀ + 1) * f := by
      have := mul_le_mul hX iϑ.2 nuϑ hX₀
      linarith
    have q3 := mul_le_mul_of_nonneg_left q1 (show 0 ≤ P * (e₀ + 1 / ((n : ℝ) + 1)) by positivity)
    have q4 := mul_le_mul_of_nonneg_left q2 hR0
    linarith
  -- together
  have e10 : ∑ j, h.1 (pls L n j) * (kap L ħ n * (epl ħ t * wq (wV S.ct j) _ (wV_le S.ct j) ((hj j).mulQ u))) = x * (d * ∫ z, FF c D χ (fun j => h.1 (pls L n j)) z * ‖embU n 1 u z‖ ^ 2 ∂muU n) := by
    rw [← e1, ← mul_assoc, show x * d = kap L ħ n * epl ħ t by rw [kap_epl hħ, hx, hd]; ring, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e11 : ∫ z, (FF c D χ (fun j => h.1 (pls L n j)) z - g z) * ‖embU n 1 u z‖ ^ 2 ∂muU n = ∫ z, FF c D χ (fun j => h.1 (pls L n j)) z * ‖embU n 1 u z‖ ^ 2 ∂muU n - ∫ z, g z * ‖embU n 1 u z‖ ^ 2 ∂muU n := by
    rw [← integral_sub i1 ig]; exact integral_congr_ae (ae_of_all _ fun z => sub_mul _ _ _)
  rw [← ha, e10]
  have e12 : x * (d * ∫ z, FF c D χ (fun j => h.1 (pls L n j)) z * ‖embU n 1 u z‖ ^ 2 ∂muU n) + x * (a * ∑ j, (Test.D (Test.D h)).1 (pls L n j) * ps (hk j) u) =
      x * (d * ∫ z, (FF c D χ (fun j => h.1 (pls L n j)) z - g z) * ‖embU n 1 u z‖ ^ 2 ∂muU n) + x * (d * ∫ z, g z * ‖embU n 1 u z‖ ^ 2 ∂muU n + a * ∑ j, (Test.D (Test.D h)).1 (pls L n j) * ps (hk j) u) := by rw [e11]; ring
  rw [e12]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul x, abs_of_pos x0]
  have s2 := mul_le_mul hX r1 (abs_nonneg _) hX₀
  obtain ⟨m, hmm⟩ : ∃ m, m = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by rw [hmm]; positivity
  rw [← hmm] at s2 r2 ⊢
  have w1 : 0 ≤ P * (X₀ + E) * f := by positivity
  have w2 : 0 ≤ R * (X₀ + 1) * (e₀ + m) := by positivity
  have w3 : 0 ≤ X₀ * (L ^ 2 * H * Bf) * (e₀ + f) := by positivity
  nlinarith

end force

end RH.GravityLaw.OnTheWall

#print axioms RH.GravityLaw.OnTheWall.tst
#print axioms RH.GravityLaw.OnTheWall.w_force
