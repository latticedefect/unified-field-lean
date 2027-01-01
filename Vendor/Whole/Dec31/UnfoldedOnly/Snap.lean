import Vendor.Whole.Dec31.UnfoldedOnly.Field
import Vendor.Whole.Dec31.UnfoldedOnly.Flux

/-!
# The smoothed states at one moment

Eighteenth file of the second half of Root II on the unfolded lattice. `SnU` collects what is used of a smoothed state `u` at one time: its energy, the part `ϑu` that is far from the path with its energy, and the term `p` from the change of the coupling.

* **`snap`**: a smoothed state has these bounds; the number `f` for what is far is `(2 + 2/μ)(μ/2 ‖ϑy‖² + …) + …`.
* `cut_cost`: what the cut-off costs the law of the current. `cut_p`: the term of `p` in it.
* `vel_cost`: the difference of the current and the rate of change of the position. `pos_cost`, `pos_p`: the position itself is small, and its term of `p`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.EinsteinLimit (dens₀)

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff

/-- What is used of a smoothed state at one time. -/
structure SnU (L ħ : ℝ) (n : ℕ) (t : ℝ) {ϑ : Cf n → ℝ} {Bϑ : ℝ} (hϑ : Far ϑ Bϑ) (u p : QU n 1) (E f ν : ℝ) : Prop where
  unit : ‖embU n 1 u‖ ≤ 1
  kin : kap L ħ n * ∑ i, ∑ b, ‖gradU i b u‖ ^ 2 ≤ E
  pot : dens₀ L n * Real.exp (-2 * t) * ∑ i, ‖gapC n i u‖ ^ 2 ≤ E
  mass : kap L ħ n * ((n : ℝ) + 1) ≤ f
  far : ‖hϑ.cut (embU n 1 u)‖ ^ 2 ≤ f
  fkin : kap L ħ n * ∑ i, ∑ b, ‖hϑ.cut (gradU i b u)‖ ^ 2 ≤ f
  fpot : dens₀ L n * Real.exp (-2 * t) * ∑ i, ‖hϑ.cut (gapC n i u)‖ ^ 2 ≤ f
  drv : ‖embU n 1 p‖ ^ 2 ≤ ν

theorem two_sq {H : Type*} [NormedAddCommGroup H] (x y : H) : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem kap_epl {ħ : ℝ} (hħ : 0 < ħ) (L : ℝ) (n : ℕ) (t : ℝ) : kap L ħ n * epl ħ t = dens₀ L n * Real.exp (-2 * t) := by rw [kap, epl]; field_simp

/-- **A smoothed state has these bounds.** -/
theorem snap {L ħ : ℝ} (hL : 0 < L) (hħ : 0 < ħ) {n : ℕ} {μ E e G : ℝ} (hμ : 0 < μ) (t : ℝ) {ϑ : Cf n → ℝ} {Bϑ : ℝ} (hϑ : Far ϑ Bϑ) (hG : ∀ i b' z, ‖DD (dir b') i (fun z => (ϑ z : ℂ)) z‖ ≤ G) {q : QU n 1} (hq : ‖embU n 1 q‖ ≤ 1)
    (hE : kap L ħ n * en (epl ħ t) q ≤ E) (he : ‖hϑ.cut (embU n 1 q)‖ ^ 2 ≤ e) :
    SnU L ħ n t hϑ (smU hL hħ μ t (embU n 1 q)) (dsU hL hħ μ t (smU hL hħ μ t (embU n 1 q))) (E + kap L ħ n)
      ((2 + 2 / μ) * (μ / 2 * e + 2 * G ^ 2 * (kap L ħ n * ((n : ℝ) + 1))) + (1 + 4 * G ^ 2) * (kap L ħ n * ((n : ℝ) + 1))) ((E + kap L ħ n) / μ) := by
  have hk := kap_pos hL hħ n
  have hε := epl_pos hħ t
  obtain ⟨b1, b2, -, b4⟩ := smU_bounds hL hħ hμ t hq hE
  have b5 := far_bound hL hħ hμ t (embU n 1 q) hϑ.inv
  obtain ⟨u, hu⟩ : ∃ u, u = smU hL hħ μ t (embU n 1 q) := ⟨_, rfl⟩
  rw [← hu] at b1 b2 b4 b5 ⊢
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have gb : ∀ i b, ‖bmul (hϑ.inv.gr i b) Bϑ (hϑ.inv.grad i b) (embU n 1 u)‖ ^ 2 ≤ G ^ 2 := fun i b => by
    have e1 : bmul (hϑ.inv.gr i b) Bϑ (hϑ.inv.grad i b) (embU n 1 u) = bmul (hϑ.inv.gr i b) G (hG i b) (embU n 1 u) := Lp.ext ((bmul_ae (hϑ.inv.gr i b) (hϑ.inv.grad i b) _).trans (bmul_ae (hϑ.inv.gr i b) (hG i b) _).symm)
    have G0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 true fun _ => UpperHalfPlane.I)
    rw [e1]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_bmul_le _ _ _).trans (mul_le_of_le_one_right G0 b1)) 2
  have gs : ∑ i, ∑ b, ‖bmul (hϑ.inv.gr i b) Bϑ (hϑ.inv.grad i b) (embU n 1 u)‖ ^ 2 ≤ 2 * G ^ 2 * ((n : ℝ) + 1) := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => gb i b).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, ∑ b, ‖bmul (hϑ.inv.gr i b) Bϑ (hϑ.inv.grad i b) (embU n 1 u)‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = μ / 2 * e + 2 * G ^ 2 * (kap L ħ n * ((n : ℝ) + 1)) := ⟨_, rfl⟩
  have kS : kap L ħ n * S ≤ 2 * G ^ 2 * (kap L ħ n * ((n : ℝ) + 1)) := by
    have := mul_le_mul_of_nonneg_left (hS ▸ gs) hk.le
    linarith
  rw [hϑ.cut_eq, ← hS] at b5
  have b6 : kap L ħ n * en (epl ħ t) (hϑ.inv.mulQ u) + μ / 2 * ‖embU n 1 (hϑ.inv.mulQ u)‖ ^ 2 ≤ F := by
    have := mul_le_mul_of_nonneg_left he (show 0 ≤ μ / 2 by positivity)
    rw [hF]; linarith
  have p1 : 0 ≤ kap L ħ n * en (epl ħ t) (hϑ.inv.mulQ u) := mul_nonneg hk.le (en_nonneg hε.le _)
  have F0 : 0 ≤ F := le_trans (by positivity) b6
  have km : 0 < kap L ħ n * ((n : ℝ) + 1) := by positivity
  have x1 : 0 ≤ 2 / μ * F := by positivity
  have x2 : 0 ≤ 4 * G ^ 2 * (kap L ħ n * ((n : ℝ) + 1)) := by positivity
  have spl : ∀ v : QU n 1, kap L ħ n * en (epl ħ t) v = kap L ħ n * ∑ i, ∑ b, ‖gradU i b v‖ ^ 2 + dens₀ L n * Real.exp (-2 * t) * ∑ i, ‖gapC n i v‖ ^ 2 := fun v => by
    rw [en, mul_add, ← mul_assoc, kap_epl hħ]
  have hd := dens_pos hL n
  have q1 : ∀ v : QU n 1, 0 ≤ kap L ħ n * ∑ i, ∑ b, ‖gradU i b v‖ ^ 2 := fun v => mul_nonneg hk.le (grad_nonneg v)
  have q2 : ∀ v : QU n 1, 0 ≤ dens₀ L n * Real.exp (-2 * t) * ∑ i, ‖gapC n i v‖ ^ 2 := fun v => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  rw [← hF]
  have c0 : embU n 1 (hϑ.inv.mulQ u) = hϑ.cut (embU n 1 u) := by rw [hϑ.inv.mulQ_none, hϑ.cut_eq]
  have c1 : ∀ i b, hϑ.cut (gradU i b u) = gradU i b (hϑ.inv.mulQ u) - bmul (hϑ.inv.gr i b) Bϑ (hϑ.inv.grad i b) (embU n 1 u) := fun i b => by
    have : gradU i b (hϑ.inv.mulQ u) = bmul hϑ.inv.fn Bϑ hϑ.inv.fn_le (gradU i b u) + bmul (hϑ.inv.gr i b) Bϑ (hϑ.inv.grad i b) (embU n 1 u) := hϑ.inv.mulQ_grad u i b
    rw [this, hϑ.cut_eq, add_sub_cancel_right]
  have c2 : ∀ i, hϑ.cut (gapC n i u) = gapC n i (hϑ.inv.mulQ u) := fun i => by
    have : gapC n i (hϑ.inv.mulQ u) = bmul hϑ.inv.fn Bϑ hϑ.inv.fn_le (gapC n i u) := hϑ.inv.mulQ_gap u i
    rw [this, hϑ.cut_eq]
  refine ⟨b1, by have := spl u; have := q2 u; linarith, by have := spl u; have := q1 u; linarith, by nlinarith, ?_, ?_, ?_, by rw [le_div_iff₀ hμ, mul_comm]; exact b4⟩
  · rw [← c0]
    have h1 : ‖embU n 1 (hϑ.inv.mulQ u)‖ ^ 2 ≤ 2 / μ * F := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith
    linarith
  · have h1 : ∑ i, ∑ b, ‖hϑ.cut (gradU i b u)‖ ^ 2 ≤ 2 * ∑ i, ∑ b, ‖gradU i b (hϑ.inv.mulQ u)‖ ^ 2 + 2 * S := by
      rw [hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun b _ => by rw [c1]; exact two_sq _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hk.le
    have h3 := spl (hϑ.inv.mulQ u)
    have h4 := q2 (hϑ.inv.mulQ u)
    have h5 : 0 ≤ μ / 2 * ‖embU n 1 (hϑ.inv.mulQ u)‖ ^ 2 := by positivity
    nlinarith
  · simp only [c2]
    have h3 := spl (hϑ.inv.mulQ u)
    have h4 := q1 (hϑ.inv.mulQ u)
    have h5 : 0 ≤ μ / 2 * ‖embU n 1 (hϑ.inv.mulQ u)‖ ^ 2 := by positivity
    linarith

/-! ## 1. Sums over the points -/

section sums

variable {L ħ : ℝ} {n : ℕ} {t : ℝ} {ϑ : Cf n → ℝ} {Bϑ : ℝ} {hϑ : Far ϑ Bϑ} {u p : QU n 1} {E f ν : ℝ}

/-- Cauchy and Schwarz for two sums with the unit of the energies. -/
theorem sum_cs {ι : Type*} [Fintype ι] {k : ℝ} (hk : 0 ≤ k) {x y : ι → ℝ} {X Y : ℝ} (hX : k * ∑ i, x i ^ 2 ≤ X) (hY : k * ∑ i, y i ^ 2 ≤ Y) : k * ∑ i, x i * y i ≤ √X * √Y := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y
  have h2 := mul_le_mul_of_nonneg_left h1 hk
  have h3 : k * (√(∑ i, x i ^ 2) * √(∑ i, y i ^ 2)) = √(k * ∑ i, x i ^ 2) * √(k * ∑ i, y i ^ 2) := by
    rw [Real.sqrt_mul hk, Real.sqrt_mul hk]
    nth_rw 1 [← Real.mul_self_sqrt hk]; ring
  rw [h3] at h2
  exact h2.trans (mul_le_mul (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hY) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- The sum of square roots of energies of the points, in the units of the classical lattice. -/
theorem sum_root (hL : 0 < L) (hħ : 0 < ħ) {x : Fin (n + 1) → ℝ} {X : ℝ} (hX : kap L ħ n * ∑ i, x i ^ 2 ≤ X) : ħ * ∑ i, x i ≤ √(2 * L) * √X := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin (n + 1) => (1 : ℝ)) x
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hħ.le
  refine h2.trans ?_
  have hm : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
  have h3 : ħ * (√((n + 1 : ℕ) : ℝ) * √(∑ i, x i ^ 2)) = √(2 * L * (kap L ħ n * ∑ i, x i ^ 2)) := by
    have e : 2 * L * (kap L ħ n * ∑ i, x i ^ 2) = ħ ^ 2 * (((n + 1 : ℕ) : ℝ) * ∑ i, x i ^ 2) := by rw [kap, dens₀]; push_cast; field_simp
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hħ.le, Real.sqrt_mul hm]
  rw [h3, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hX (by positivity))

variable {χ χ₂ : ℂ → ℝ} {K K₂ : Set ℍ} {α β s₀ C₀ : ℝ} (hc : Cut χ χ₂ K K₂ α β s₀ C₀) {B B' : ℝ} (h : ∀ j : Fin (n + 1), Inv (tg j (siteU (N := n) χ j)) B)

include hc h in
/-- The derivatives of a state along the motions of its points. -/
theorem sum_DU (hk : 0 < kap L ħ n) (hS : SnU L ħ n t hϑ u p E f ν) : kap L ħ n * ∑ j, ‖hc.DU j u‖ ^ 2 ≤ 8 * C₀ ^ 2 * B ^ 2 * (E + f) := by
  have B0 : 0 ≤ B := (h 0).nonneg
  have h1 : ∀ j, ‖hc.DU j u‖ ^ 2 ≤ 2 * C₀ ^ 2 * (2 * B ^ 2 * ∑ b, ‖gradU j b u‖ ^ 2 + 4 * B ^ 2) := fun j => by
    refine (DU_le hc j (h j) u).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h2 : ∀ b, ‖gradU j b ((h j).mulQ u)‖ ^ 2 ≤ 2 * B ^ 2 * ‖gradU j b u‖ ^ 2 + 2 * B ^ 2 := fun b => by
      have e : gradU j b ((h j).mulQ u) = bmul (h j).fn B (h j).fn_le (gradU j b u) + bmul ((h j).gr j b) B ((h j).grad j b) (embU n 1 u) := (h j).mulQ_grad u j b
      rw [e]
      have a1 := pow_le_pow_left₀ (norm_nonneg _) (norm_bmul_le (h j).fn (h j).fn_le (gradU j b u)) 2
      have a2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_bmul_le ((h j).gr j b) ((h j).grad j b) (embU n 1 u)).trans (mul_le_of_le_one_right B0 hS.unit)) 2
      have a3 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (bmul (h j).fn B (h j).fn_le (gradU j b u)) (bmul ((h j).gr j b) B ((h j).grad j b) (embU n 1 u))) 2
      nlinarith [sq_nonneg (‖bmul (h j).fn B (h j).fn_le (gradU j b u)‖ - ‖bmul ((h j).gr j b) B ((h j).grad j b) (embU n 1 u)‖)]
    refine (Finset.sum_le_sum fun b _ => h2 b).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]; push_cast; ring
  have h2 : ∑ j, ‖hc.DU j u‖ ^ 2 ≤ 2 * C₀ ^ 2 * (2 * B ^ 2 * ∑ j, ∑ b, ‖gradU j b u‖ ^ 2 + 4 * B ^ 2 * ((n : ℝ) + 1)) := by
    refine (Finset.sum_le_sum fun j _ => h1 j).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have h3 := mul_le_mul_of_nonneg_left h2 hk.le
  refine h3.trans ?_
  have h4 := mul_le_mul_of_nonneg_left hS.kin (show 0 ≤ 4 * C₀ ^ 2 * B ^ 2 by positivity)
  have h5 := mul_le_mul_of_nonneg_left hS.mass (show 0 ≤ 8 * C₀ ^ 2 * B ^ 2 by positivity)
  have h6 : 0 ≤ C₀ ^ 2 * B ^ 2 * E := mul_nonneg (by positivity) ((mul_nonneg hk.le (grad_nonneg u)).trans hS.kin)
  nlinarith

/-- **What the cut-off costs the law of the current.** -/
theorem cut_cost (hk : 0 < kap L ħ n) (hS : SnU L ħ n t hϑ u p E f ν) (hB' : 0 ≤ B') (h' : ∀ j i z, ‖(h j).lp i z‖ ≤ B') {a : Fin (n + 1) → ℝ} {H : ℝ} (hH : ∀ j, |a j| ≤ H)
    (hf : ∀ j, a j ≠ 0 → ∀ z ∈ gset j, ϑ z ≠ 1 → χ =ᶠ[𝓝 (z j : ℂ)] fun _ => 1) :
    |∑ j, a j * (kap L ħ n * (2 * (⟪hc.DU j u, (h j).cm (h' j) u⟫_ℂ).re))| ≤ 2 * H * (√(8 * C₀ ^ 2 * B ^ 2 * (E + f)) * √((2 * B' ^ 2 + 16 * B ^ 2) * f)) := by
  have B0 : 0 ≤ B := (h 0).nonneg
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  obtain ⟨y, hy⟩ : ∃ y : Fin (n + 1) → ℝ, y = fun j => B' * ‖hϑ.cut (embU n 1 u)‖ + 2 * B * ∑ b, ‖hϑ.cut (gradU j b u)‖ := ⟨_, rfl⟩
  have y0 : ∀ j, 0 ≤ y j := fun j => by rw [hy]; have := Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => norm_nonneg (hϑ.cut (gradU j b u)); positivity
  have h1 : ∀ j, |a j * (kap L ħ n * (2 * (⟪hc.DU j u, (h j).cm (h' j) u⟫_ℂ).re))| ≤ 2 * H * (kap L ħ n * (‖hc.DU j u‖ * y j)) := fun j => by
    by_cases ha : a j = 0
    · rw [ha, zero_mul, abs_zero]; have := y0 j; positivity
    · have h2 := cm_le j hϑ hc.one (h j) (h' j) (hf j ha) u
      have h3 := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (hc.DU j u) ((h j).cm (h' j) u))
      have h4 : |(⟪hc.DU j u, (h j).cm (h' j) u⟫_ℂ).re| ≤ ‖hc.DU j u‖ * y j := h3.trans (mul_le_mul_of_nonneg_left (by rw [hy]; exact h2) (norm_nonneg _))
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hk, abs_two]
      calc _ ≤ H * (kap L ħ n * (2 * (‖hc.DU j u‖ * y j))) := mul_le_mul (hH j) (by gcongr) (by positivity) H0
        _ = _ := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => h1 j).trans ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_cs hk.le (sum_DU hc h hk hS) ?_) (by positivity)
  have h5 : ∀ j, y j ^ 2 ≤ 2 * B' ^ 2 + 16 * B ^ 2 * ∑ b, ‖hϑ.cut (gradU j b u)‖ ^ 2 := fun j => by
    have u1 : ‖hϑ.cut (embU n 1 u)‖ ≤ 1 := (norm_bmul_le _ _ _).trans (by rw [one_mul]; exact hS.unit)
    have u2 := pow_le_one₀ (n := 2) (norm_nonneg _) u1
    rw [hy]
    simp only [Fintype.sum_bool]
    obtain ⟨x, hx⟩ : ∃ x, x = ‖hϑ.cut (embU n 1 u)‖ := ⟨_, rfl⟩
    obtain ⟨c, hcc⟩ : ∃ c, c = ‖hϑ.cut (gradU j true u)‖ := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, d = ‖hϑ.cut (gradU j false u)‖ := ⟨_, rfl⟩
    rw [← hx] at u2 ⊢
    rw [← hcc, ← hd]
    have i1 : (B' * x + 2 * B * (c + d)) ^ 2 ≤ 2 * B' ^ 2 * x ^ 2 + 16 * B ^ 2 * (c ^ 2 + d ^ 2) := by
      nlinarith [sq_nonneg (B' * x - 2 * B * (c + d)), mul_nonneg (sq_nonneg B) (sq_nonneg (c - d))]
    have i2 := mul_le_mul_of_nonneg_left u2 (show 0 ≤ 2 * B' ^ 2 by positivity)
    linarith
  have h6 : ∑ j, y j ^ 2 ≤ 2 * B' ^ 2 * ((n : ℝ) + 1) + 16 * B ^ 2 * ∑ j, ∑ b, ‖hϑ.cut (gradU j b u)‖ ^ 2 := by
    refine (Finset.sum_le_sum fun j _ => h5 j).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; push_cast; ring
  have h7 := mul_le_mul_of_nonneg_left h6 hk.le
  have h8 := mul_le_mul_of_nonneg_left hS.mass (show 0 ≤ 2 * B' ^ 2 by positivity)
  have h9 := mul_le_mul_of_nonneg_left hS.fkin (show 0 ≤ 16 * B ^ 2 by positivity)
  linarith

/-- **The term of the change of the coupling in the law of the current.** -/
theorem cut_p (hL : 0 < L) (hħ : 0 < ħ) (hS : SnU L ħ n t hϑ u p E f ν) {a : Fin (n + 1) → ℝ} {H : ℝ} (hH : ∀ j, |a j| ≤ H) :
    |∑ j, a j * (2 * ħ * (⟪embU n 1 ((h j).mulQ p), hc.DU j u⟫_ℂ).im)| ≤ 2 * H * B * √ν * (√(2 * L) * √(8 * C₀ ^ 2 * B ^ 2 * (E + f))) := by
  have B0 : 0 ≤ B := (h 0).nonneg
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  have hk := kap_pos hL hħ n
  have pn : ‖embU n 1 p‖ ≤ √ν := Real.le_sqrt_of_sq_le hS.drv
  have h1 : ∀ j, |a j * (2 * ħ * (⟪embU n 1 ((h j).mulQ p), hc.DU j u⟫_ℂ).im)| ≤ 2 * H * B * √ν * (ħ * ‖hc.DU j u‖) := fun j => by
    have h3 := (Complex.abs_im_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (embU n 1 ((h j).mulQ p)) (hc.DU j u))
    have h4 : ‖embU n 1 ((h j).mulQ p)‖ ≤ B * √ν := by
      rw [(h j).mulQ_none]; exact (norm_bmul_le _ _ _).trans (mul_le_mul_of_nonneg_left pn B0)
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hħ]
    calc _ ≤ H * (2 * ħ * ((B * √ν) * ‖hc.DU j u‖)) := mul_le_mul (hH j) (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))) (by positivity)) (by positivity) H0
      _ = _ := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => h1 j).trans ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_root hL hħ (sum_DU hc h hk hS)) (by positivity)

/-- **The current is the rate of change of the position.** -/
theorem vel_cost (hL : 0 < L) (hħ : 0 < ħ) (hS : SnU L ħ n t hϑ u p E f ν) {Bf : ℝ} (hk : ∀ (j : Fin (n + 1)) (k : Fin 3), Inv (tg j (siteU (N := n) (fk χ k) j)) Bf) {a : Fin (n + 1) → ℝ} {H : ℝ} (hH : ∀ j, |a j| ≤ H)
    (w : Fin (n + 1) → ℂ) {A δ : ℝ} (hδ : 0 ≤ δ) (hA : ∀ j b, ∀ z : ℍ, |∑ k, ck α β k (w j) * dS (fk χ k) (dir b) z - kv χ α β (dir b) z| ≤ A)
    (hnear : ∀ j, a j ≠ 0 → ∀ z ∈ gset j, ϑ z ≠ 1 → ∀ b, |∑ k, ck α β k (w j) * dS (fk χ k) (dir b) (z j) - kv χ α β (dir b) (z j)| ≤ δ) :
    |∑ j, a j * (ħ * (∑ k, ck α β k (w j) * (∑ i, ∑ b, ⟪bmul ((hk j k).gr i b) Bf ((hk j k).grad i b) (embU n 1 u), gradU i b u⟫_ℂ).im - cu hc j (h j) u))| ≤ 2 * H * (δ + A * √f) * (√(2 * L) * √E) := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  have hkp := kap_pos hL hħ n
  have A0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 true UpperHalfPlane.I)
  have fn : ‖hϑ.cut (embU n 1 u)‖ ≤ √f := Real.le_sqrt_of_sq_le hS.far
  have h1 : ∀ j, |a j * (ħ * (∑ k, ck α β k (w j) * (∑ i, ∑ b, ⟪bmul ((hk j k).gr i b) Bf ((hk j k).grad i b) (embU n 1 u), gradU i b u⟫_ℂ).im - cu hc j (h j) u))| ≤ 2 * H * (δ + A * √f) * (ħ * √(∑ b, ‖gradU j b u‖ ^ 2)) := fun j => by
    by_cases ha : a j = 0
    · rw [ha, zero_mul, abs_zero]; positivity
    · have h2 := compare hc j hϑ (h j) (siteF_fk hc.one) (hk j) (fun k => ck α β k (w j)) hδ (hA j) (hnear j ha) u
      rw [abs_mul, abs_mul, abs_of_pos hħ]
      have h3 : 2 * (δ * ‖embU n 1 u‖ + A * ‖hϑ.cut (embU n 1 u)‖) ≤ 2 * (δ + A * √f) := by
        have := mul_le_of_le_one_right hδ hS.unit
        have := mul_le_mul_of_nonneg_left fn A0
        linarith
      calc _ ≤ H * (ħ * (2 * (δ + A * √f) * √(∑ b, ‖gradU j b u‖ ^ 2))) := mul_le_mul (hH j) (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _))) hħ.le) (by positivity) H0
        _ = _ := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => h1 j).trans ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_root hL hħ ?_) (by positivity)
  have : ∀ j, √(∑ b, ‖gradU j b u‖ ^ 2) ^ 2 = ∑ b, ‖gradU j b u‖ ^ 2 := fun j => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)
  simp only [this]
  exact hS.kin

/-- The mean of a combination of functions, against a number. -/
theorem mean_cost (hS : SnU L ħ n t hϑ u p E f ν) {Bf : ℝ} {φ : Fin 3 → Cf n → ℝ} (hk : ∀ k, Inv (φ k) Bf) (c : Fin 3 → ℝ) (x : ℝ) {δ A : ℝ} (hδ : 0 ≤ δ) (hA : ∀ z, |∑ k, c k * φ k z - x| ≤ δ + A * ϑ z ^ 2) (hA0 : 0 ≤ A) :
    |∑ k, c k * ps (hk k) u - x * ‖embU n 1 u‖ ^ 2| ≤ δ + A * f := by
  have i0 := integrable_sq (embU n 1 u)
  have ik : ∀ k, Integrable (fun z => φ k z * ‖embU n 1 u z‖ ^ 2) (muU n) := fun k => i0.bdd_mul (c := Bf) (by
    have := Complex.continuous_re.comp (hk k).smooth.c1.continuous
    exact (this.congr fun z => Complex.ofReal_re _).aestronglyMeasurable) (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact (hk k).bd z)
  have e1 : ∀ k, ps (hk k) u = ∫ z, φ k z * ‖embU n 1 u z‖ ^ 2 ∂muU n := fun k => by
    rw [ps, inner_bmul]
    have : ∫ z, (hk k).fn z * ((‖embU n 1 u z‖ ^ 2 : ℝ) : ℂ) ∂muU n = ((∫ z, φ k z * ‖embU n 1 u z‖ ^ 2 ∂muU n : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all _ fun z => (Complex.ofReal_mul _ _).symm)
    rw [this, Complex.ofReal_re]
  have ix : Integrable (fun z => (∑ k, c k * φ k z - x) * ‖embU n 1 u z‖ ^ 2) (muU n) := by
    have := (integrable_finsetSum Finset.univ fun k _ => (ik k).const_mul (c k)).sub (i0.const_mul x)
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply, Finset.sum_apply, sub_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ k, c k * ps (hk k) u - x * ‖embU n 1 u‖ ^ 2 = ∫ z, (∑ k, c k * φ k z - x) * ‖embU n 1 u z‖ ^ 2 ∂muU n := by
    have e3 : (fun z => (∑ k, c k * φ k z - x) * ‖embU n 1 u z‖ ^ 2) = fun z => ∑ k, c k * (φ k z * ‖embU n 1 u z‖ ^ 2) - x * ‖embU n 1 u z‖ ^ 2 := funext fun z => by
      rw [sub_mul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e3, integral_sub (integrable_finsetSum _ fun k _ => (ik k).const_mul _) (i0.const_mul x), integral_finsetSum _ fun k _ => (ik k).const_mul _, integral_const_mul, ← norm_sq_ae (EventuallyEq.refl _ _)]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [e1, integral_const_mul]
  have ec : (fun z => ‖hϑ.cut (embU n 1 u) z‖ ^ 2) =ᵐ[muU n] fun z => ϑ z ^ 2 * ‖embU n 1 u z‖ ^ 2 := (hϑ.cut_ae (embU n 1 u)).mono fun z hz => by
    simp only [hz, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have iϑ : Integrable (fun z => ϑ z ^ 2 * ‖embU n 1 u z‖ ^ 2) (muU n) := (integrable_sq _).congr ec
  rw [e2]
  have h1 := norm_integral_le_of_norm_le (f := fun z => (∑ k, c k * φ k z - x) * ‖embU n 1 u z‖ ^ 2) ((i0.const_mul δ).add (iϑ.const_mul A)) (ae_of_all _ fun z => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_right (hA z) (show 0 ≤ ‖embU n 1 u z‖ ^ 2 by positivity)
    simp only [Pi.add_apply]
    linarith)
  rw [Real.norm_eq_abs, integral_add' (i0.const_mul δ) (iϑ.const_mul A), integral_const_mul, integral_const_mul, ← norm_sq_ae (EventuallyEq.refl _ _), ← integral_congr_ae ec, ← norm_sq_ae (EventuallyEq.refl _ _)] at h1
  refine h1.trans (add_le_add (mul_le_of_le_one_right hδ (pow_le_one₀ (norm_nonneg _) hS.unit)) (mul_le_mul_of_nonneg_left hS.far hA0))

/-- The term of the change of the coupling in the derivative of the position. -/
theorem pos_p (hS : SnU L ħ n t hϑ u p E f ν) {Bf : ℝ} {φ : Cf n → ℝ} (hk : Inv φ Bf) : |2 * (⟪embU n 1 p, bmul hk.fn Bf hk.fn_le (embU n 1 u)⟫_ℂ).re| ≤ 2 * Bf * √ν := by
  have pn : ‖embU n 1 p‖ ≤ √ν := Real.le_sqrt_of_sq_le hS.drv
  have h1 := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (embU n 1 p) (bmul hk.fn Bf hk.fn_le (embU n 1 u)))
  have h2 : ‖bmul hk.fn Bf hk.fn_le (embU n 1 u)‖ ≤ Bf := (norm_bmul_le _ _ _).trans (mul_le_of_le_one_right hk.nonneg hS.unit)
  rw [abs_mul, abs_two]
  have := mul_le_mul pn h2 (norm_nonneg _) (Real.sqrt_nonneg _)
  linarith

end sums

/-! ## 2. The bonds of the current in a state -/

/-- `wq` as an integral. -/
theorem wq_int {N : ℕ} {w : C(Cf N, ℂ)} {B : ℝ} (hw : ∀ z, ‖w z‖ ≤ B) (x : QU N 1) : Integrable (fun z => (w z).re * (1 + coupling z) * ‖embU N 1 x z‖ ^ 2) (muU N) ∧ wq w B hw x = ∫ z, (w z).re * (1 + coupling z) * ‖embU N 1 x z‖ ^ 2 ∂muU N := by
  have cw : Continuous fun z => (w z).re := Complex.continuous_re.comp w.continuous
  have bw : ∀ z, ‖(w z).re‖ ≤ B := fun z => (Complex.abs_re_le_norm _).trans (hw z)
  have i0 := integrable_sq (embU N 1 x)
  obtain ⟨i1, -⟩ := int_coupling x
  have j0 := i0.bdd_mul (c := B) cw.aestronglyMeasurable (ae_of_all _ bw)
  have j1 := i1.bdd_mul (c := B) cw.aestronglyMeasurable (ae_of_all _ bw)
  have e : (fun z => (w z).re * (1 + coupling z) * ‖embU N 1 x z‖ ^ 2) = fun z => (w z).re * ‖embU N 1 x z‖ ^ 2 + (w z).re * (coupling z * ‖embU N 1 x z‖ ^ 2) := funext fun z => by ring
  have k : ∀ y : HU N, (⟪y, bmul w B hw y⟫_ℂ).re = ∫ z, (w z).re * ‖y z‖ ^ 2 ∂muU N := fun y => by
    rw [inner_bmul]
    have hi : Integrable (fun z => w z * ((‖y z‖ ^ 2 : ℝ) : ℂ)) (muU N) := ((integrable_sq y).ofReal (𝕜 := ℂ)).bdd_mul (c := B) w.continuous.aestronglyMeasurable (ae_of_all _ hw)
    rw [show (∫ z, w z * ((‖y z‖ ^ 2 : ℝ) : ℂ) ∂muU N).re = ∫ z, (w z * ((‖y z‖ ^ 2 : ℝ) : ℂ)).re ∂muU N from (integral_re (𝕜 := ℂ) hi).symm]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [Complex.re_mul_ofReal])
  have eg : ∀ i, (fun z => (w z).re * ‖gapC N i x z‖ ^ 2) =ᵐ[muU N] fun z => (w z).re * (gap i z ^ 2 * ‖embU N 1 x z‖ ^ 2) := fun i => (gapC_ae i x).mono fun z hz => by
    simp only [hz, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have ig : ∀ i, Integrable (fun z => (w z).re * (gap i z ^ 2 * ‖embU N 1 x z‖ ^ 2)) (muU N) := fun i => ((integrable_sq (gapC N i x)).bdd_mul (c := B) cw.aestronglyMeasurable (ae_of_all _ bw)).congr (eg i)
  rw [e]
  refine ⟨j0.add j1, ?_⟩
  rw [integral_add j0 j1, wq, k]
  congr 1
  rw [Finset.sum_congr rfl fun i _ => (k _).trans (integral_congr_ae (eg i)), ← integral_finsetSum _ fun i _ => ig i]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [coupling, Finset.sum_mul, Finset.mul_sum])

/-- **The bonds of the current in a state.** -/
theorem flx_int {L : ℝ} {n : ℕ} {χ χ₂ : ℂ → ℝ} {K K₂ : Set ℍ} {α β s₀ C₀ : ℝ} (hc : Cut χ χ₂ K K₂ α β s₀ C₀) {B : ℝ} (hj : ∀ j : Fin (n + 1), Inv (tg j (siteU (N := n) χ j)) B) (h : Test L) (u : QU n 1) :
    Integrable (fun z => flx L n χ χ₂ α β h z * ‖embU n 1 u z‖ ^ 2) (muU n) ∧
      dens₀ L n * ∑ j : Fin (n + 1), h.1 (j * (L / ((n : ℝ) + 1))) * wq (hc.wD j) _ (wD_le hc j) ((hj j).mulQ u) = ∫ z, flx L n χ χ₂ α β h z * ‖embU n 1 u z‖ ^ 2 ∂muU n := by
  have e1 : ∀ j, (fun z => (hc.wD j z).re * (1 + coupling z) * ‖embU n 1 ((hj j).mulQ u) z‖ ^ 2) =ᵐ[muU n] fun z => Tj χ χ₂ α β j z * ‖embU n 1 u z‖ ^ 2 := fun j => by
    filter_upwards [bmul_ae (hj j).fn (hj j).fn_le (embU n 1 u)] with z hz
    have e2 : embU n 1 ((hj j).mulQ u) z = (tg j (siteU χ j) z : ℂ) * embU n 1 u z := by rw [(hj j).mulQ_none]; exact hz
    have e3 : (hc.wD j z).re = tg j (dcp χ₂ α β j) z / (1 + coupling z) := Complex.ofReal_re _
    have := coupling_nn z
    rw [e2, e3, Tj, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
  have i1 : ∀ j, Integrable (fun z => Tj χ χ₂ α β j z * ‖embU n 1 u z‖ ^ 2) (muU n) := fun j => (wq_int (wD_le hc j) ((hj j).mulQ u)).1.congr (e1 j)
  have e4 : (fun z => flx L n χ χ₂ α β h z * ‖embU n 1 u z‖ ^ 2) = fun z => dens₀ L n * ∑ j : Fin (n + 1), h.1 (j * (L / ((n : ℝ) + 1))) * (Tj χ χ₂ α β j z * ‖embU n 1 u z‖ ^ 2) := funext fun z => by
    rw [flx, mul_assoc, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  have i2 := integrable_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) => (i1 j).const_mul (h.1 ((j : ℝ) * (L / ((n : ℝ) + 1))))
  rw [e4]
  refine ⟨i2.const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun j _ => (i1 j).const_mul _]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, (wq_int (wD_le hc j) ((hj j).mulQ u)).2, integral_congr_ae (e1 j)]

/-- **The bonds of the current in a state near the path.** -/
theorem flx_cost {L ħ : ℝ} {n : ℕ} (hL : 0 < L) {t : ℝ} {ϑ : Cf n → ℝ} {Bϑ : ℝ} {hϑ : Far ϑ Bϑ} {u p : QU n 1} {E f ν : ℝ} (hS : SnU L ħ n t hϑ u p E f ν) {χ χ₂ : ℂ → ℝ} {K K₂ : Set ℍ} {α β s₀ C₀ : ℝ} (hc : Cut χ χ₂ K K₂ α β s₀ C₀) {B : ℝ}
    (hj : ∀ j : Fin (n + 1), Inv (tg j (siteU (N := n) χ j)) B) (h : Test L) {I C₁ C₂ r : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hr : 0 ≤ r) (good : ∀ z, ϑ z ≠ 1 → |flx L n χ χ₂ α β h z - I| ≤ C₁ * r * (1 + dens₀ L n * coupling z))
    (bad : ∀ z, |flx L n χ χ₂ α β h z| ≤ C₂ * (1 + dens₀ L n * coupling z)) :
    |Real.exp (-2 * t) * (dens₀ L n * ∑ j : Fin (n + 1), h.1 (j * (L / ((n : ℝ) + 1))) * wq (hc.wD j) _ (wD_le hc j) ((hj j).mulQ u)) - Real.exp (-2 * t) * I * ‖embU n 1 u‖ ^ 2| ≤
      C₁ * r * (Real.exp (-2 * t) + E) + (C₂ + |I|) * (Real.exp (-2 * t) + 1) * f := by
  obtain ⟨i1, e1⟩ := flx_int hc hj h u
  have i0 := integrable_sq (embU n 1 u)
  obtain ⟨iV, eV⟩ := int_coupling u
  have hd := dens_pos hL n
  have ec : ∀ x : HU n, (fun z => ‖hϑ.cut x z‖ ^ 2) =ᵐ[muU n] fun z => ϑ z ^ 2 * ‖x z‖ ^ 2 := fun x => (hϑ.cut_ae x).mono fun z hz => by
    simp only [hz, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have iϑ : Integrable (fun z => ϑ z ^ 2 * ‖embU n 1 u z‖ ^ 2) (muU n) := (integrable_sq _).congr (ec _)
  have egi : ∀ i, (fun z => ‖hϑ.cut (gapC n i u) z‖ ^ 2) =ᵐ[muU n] fun z => ϑ z ^ 2 * (gap i z ^ 2 * ‖embU n 1 u z‖ ^ 2) := fun i => by
    filter_upwards [ec (gapC n i u), gapC_ae i u] with z a b
    rw [a, b, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have iVi : ∀ i, Integrable (fun z => ϑ z ^ 2 * (gap i z ^ 2 * ‖embU n 1 u z‖ ^ 2)) (muU n) := fun i => (integrable_sq _).congr (egi i)
  have eVs : (fun z => ϑ z ^ 2 * (coupling z * ‖embU n 1 u z‖ ^ 2)) = fun z => ∑ i, ϑ z ^ 2 * (gap i z ^ 2 * ‖embU n 1 u z‖ ^ 2) := funext fun z => by rw [coupling, Finset.sum_mul, Finset.mul_sum]
  have iVϑ : Integrable (fun z => ϑ z ^ 2 * (coupling z * ‖embU n 1 u z‖ ^ 2)) (muU n) := by rw [eVs]; exact integrable_finsetSum _ fun i _ => iVi i
  have vVϑ : ∫ z, ϑ z ^ 2 * (coupling z * ‖embU n 1 u z‖ ^ 2) ∂muU n = ∑ i, ‖hϑ.cut (gapC n i u)‖ ^ 2 := by
    rw [eVs, integral_finsetSum _ fun i _ => iVi i]
    exact Finset.sum_congr rfl fun i _ => by rw [norm_sq_ae (EventuallyEq.refl _ _), integral_congr_ae (egi i)]
  have e2 : dens₀ L n * ∑ j : Fin (n + 1), h.1 (j * (L / ((n : ℝ) + 1))) * wq (hc.wD j) _ (wD_le hc j) ((hj j).mulQ u) - I * ‖embU n 1 u‖ ^ 2 = ∫ z, (flx L n χ χ₂ α β h z * ‖embU n 1 u z‖ ^ 2 - I * ‖embU n 1 u z‖ ^ 2) ∂muU n := by
    rw [e1, integral_sub i1 (i0.const_mul I), integral_const_mul, ← norm_sq_ae (EventuallyEq.refl _ _)]
  have j1 : Integrable (fun z => ‖embU n 1 u z‖ ^ 2 + dens₀ L n * (coupling z * ‖embU n 1 u z‖ ^ 2)) (muU n) := i0.add (iV.const_mul _)
  have j2 : Integrable (fun z => ϑ z ^ 2 * ‖embU n 1 u z‖ ^ 2 + dens₀ L n * (ϑ z ^ 2 * (coupling z * ‖embU n 1 u z‖ ^ 2))) (muU n) := iϑ.add (iVϑ.const_mul _)
  have maj : Integrable (fun z => C₁ * r * (‖embU n 1 u z‖ ^ 2 + dens₀ L n * (coupling z * ‖embU n 1 u z‖ ^ 2)) + (C₂ + |I|) * (ϑ z ^ 2 * ‖embU n 1 u z‖ ^ 2 + dens₀ L n * (ϑ z ^ 2 * (coupling z * ‖embU n 1 u z‖ ^ 2)))) (muU n) :=
    (j1.const_mul _).add (j2.const_mul _)
  have h1 := norm_integral_le_of_norm_le (f := fun z => flx L n χ χ₂ α β h z * ‖embU n 1 u z‖ ^ 2 - I * ‖embU n 1 u z‖ ^ 2) maj (ae_of_all _ fun z => by
    have v0 : 0 ≤ dens₀ L n * coupling z := mul_nonneg hd.le (coupling_nn z)
    have y0 : 0 ≤ ‖embU n 1 u z‖ ^ 2 := by positivity
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg y0]
    obtain ⟨y, hy⟩ : ∃ y, y = ‖embU n 1 u z‖ ^ 2 := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = dens₀ L n * coupling z := ⟨_, rfl⟩
    have e3 : C₁ * r * (‖embU n 1 u z‖ ^ 2 + dens₀ L n * (coupling z * ‖embU n 1 u z‖ ^ 2)) + (C₂ + |I|) * (ϑ z ^ 2 * ‖embU n 1 u z‖ ^ 2 + dens₀ L n * (ϑ z ^ 2 * (coupling z * ‖embU n 1 u z‖ ^ 2))) =
        (C₁ * r * (1 + v) + (C₂ + |I|) * (ϑ z ^ 2 * (1 + v))) * y := by rw [hv, hy]; ring
    rw [e3, ← hy]
    rw [← hy] at y0
    refine mul_le_mul_of_nonneg_right ?_ y0
    rw [← hv] at v0
    have t1 : 0 ≤ C₁ * r * (1 + v) := by positivity
    have t2 : 0 ≤ (C₂ + |I|) * (ϑ z ^ 2 * (1 + v)) := by positivity
    by_cases hz : ϑ z = 1
    · have b1 := bad z
      rw [← hv] at b1
      have b2 := abs_sub (flx L n χ χ₂ α β h z) I
      have b3 : |I| ≤ |I| * (1 + v) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      rw [hz]
      linarith
    · have b1 := good z hz
      rw [← hv] at b1
      linarith)
  rw [Real.norm_eq_abs, ← e2, integral_add (j1.const_mul _) (j2.const_mul _), integral_const_mul, integral_const_mul, integral_add i0 (iV.const_mul _), integral_add iϑ (iVϑ.const_mul _), integral_const_mul, integral_const_mul,
    eV, vVϑ, ← norm_sq_ae (EventuallyEq.refl _ _), ← integral_congr_ae (ec _), ← norm_sq_ae (EventuallyEq.refl _ _)] at h1
  obtain ⟨x, hx⟩ : ∃ x, x = Real.exp (-2 * t) := ⟨_, rfl⟩
  have x0 : 0 < x := hx ▸ Real.exp_pos _
  have p1 := hS.pot
  have p2 := hS.fpot
  have p3 := hS.far
  have p4 := pow_le_one₀ (n := 2) (norm_nonneg _) hS.unit
  rw [← hx] at p1 p2 ⊢
  have f0 : 0 ≤ f := (sq_nonneg _).trans p3
  have h2 := mul_le_mul_of_nonneg_left h1 x0.le
  rw [show x * (dens₀ L n * ∑ j : Fin (n + 1), h.1 (j * (L / ((n : ℝ) + 1))) * wq (hc.wD j) _ (wD_le hc j) ((hj j).mulQ u)) - x * I * ‖embU n 1 u‖ ^ 2 =
    x * (dens₀ L n * ∑ j : Fin (n + 1), h.1 (j * (L / ((n : ℝ) + 1))) * wq (hc.wD j) _ (wD_le hc j) ((hj j).mulQ u) - I * ‖embU n 1 u‖ ^ 2) by ring, abs_mul, abs_of_pos x0]
  refine h2.trans ?_
  have a1 : x * ‖embU n 1 u‖ ^ 2 + dens₀ L n * x * ∑ i, ‖gapC n i u‖ ^ 2 ≤ x + E := add_le_add (mul_le_of_le_one_right x0.le p4) p1
  have a2 : x * ‖hϑ.cut (embU n 1 u)‖ ^ 2 + dens₀ L n * x * ∑ i, ‖hϑ.cut (gapC n i u)‖ ^ 2 ≤ (x + 1) * f := by nlinarith
  have a3 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ C₁ * r by positivity)
  have a4 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ C₂ + |I| by positivity)
  calc _ = C₁ * r * (x * ‖embU n 1 u‖ ^ 2 + dens₀ L n * x * ∑ i, ‖gapC n i u‖ ^ 2) + (C₂ + |I|) * (x * ‖hϑ.cut (embU n 1 u)‖ ^ 2 + dens₀ L n * x * ∑ i, ‖hϑ.cut (gapC n i u)‖ ^ 2) := by ring
    _ ≤ _ := by linarith

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.snap
#print axioms RH.GravityLaw.UnfoldedOnly.cut_cost
#print axioms RH.GravityLaw.UnfoldedOnly.vel_cost
#print axioms RH.GravityLaw.UnfoldedOnly.mean_cost
#print axioms RH.GravityLaw.UnfoldedOnly.flx_cost
