import Vendor.Whole.Jan01.OnTheWall.Force
import Vendor.Whole.Jan01.OnTheWall.FarW
import Vendor.Whole.Dec31.UnfoldedOnly.Time

/-!
# What the cut-offs cost, near a wall

Tenth file on universes that lie on a wall. `Sit`: all the cut-offs. `SnU` (`UnfoldedOnly/Snap.lean`) is what is used of a smoothed state.

* `w_cut`: the derivative of the cut-off costs only what is far. `w_p`: the change of the coupling costs little.
* `w_vel`: the current along the wall is that of the observable `log|z − c|`, up to the distance from the wall and what is far.
* `w_force`: the force is that of the observable, bond by bond.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.OnTheWall

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow RH.GravityLaw.UnfoldedOnly
open RH.GravityLaw.EinsteinLimit (dens₀)

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real

/-- All the cut-offs near the wall. -/
structure Sit (c : ℝ) (σ : W) (D : Set ℍ) (χ χ₂ η : ℂ → ℝ) (K K₂ K₃ : Set ℍ) (s₀ C : ℝ) (K' : Set ℍ) (U₁ U₃ : Set ℂ) : Prop where
  ct : Ct c σ D χ χ₂ K K₂ s₀ C K'
  cχ : CutW σ D χ K U₁
  cη : CutW σ D η K₃ U₃
  KU : UpperHalfPlane.coe '' K ⊆ U₃

/-- The observable `log|z − c|`. -/
def fO (c : ℝ) (D : Set ℍ) (η : ℂ → ℝ) : ℍ → ℝ := rt D fun z => η z * lgp c z

/-- The factor between the field of the motion and its gradient. -/
def eO (c : ℝ) (D : Set ℍ) (η : ℂ → ℝ) : ℍ → ℝ := rt D fun z => η z * rtp c z

variable {c : ℝ} {σ : W} {D : Set ℍ} {χ χ₂ η : ℂ → ℝ} {K K₂ K₃ K' : Set ℍ} {s₀ C : ℝ} {U₁ U₃ : Set ℂ} (S : Sit c σ D χ χ₂ η K K₂ K₃ s₀ C K' U₁ U₃)

/-- A site near the wall at the accuracy `e₀`: the cut-offs are `1` around it. -/
def Near (c : ℝ) (D : Set ℍ) (η : ℂ → ℝ) (U₁ : Set ℂ) (e₀ : ℝ) : Set ℍ := {z | z ∈ D ∧ (z : ℂ) ∈ U₁ ∧ η (z : ℍ) = 1 ∧ nc c z ≤ (1 + e₀) * z.im ^ 2}

section other
variable {N : ℕ} {j : Fin (N + 1)} {ψ : ℂ → ℝ} {Kψ : Set ℍ} {B : ℝ}

/-- The function of one point does not see the others. -/
theorem other (w : Wl c σ D) (hψ : SiteW σ D ψ Kψ) (h : Inv (fun z : Cf N => rt D ψ (z j)) B) {i : Fin (N + 1)} (hi : i ≠ j) : (∀ b z, h.gr i b z = 0) ∧ ∀ z, h.lp i z = 0 := by
  have hE := ev_site (N := N) w hψ j
  have hO := off_site (N := N) w hψ j
  have cU := c2_site (N := N) hψ.smooth j
  have hg := gden_xt w sg_one hE hψ.cpt hψ.sub hO cU i
  have hl := lapH_xt w sg_one hE hψ.cpt hψ.sub hO cU i
  rw [xt_rt w hψ] at hg hl
  have g0 : ∀ z, gden i (fun z : Cf N => (rt D ψ (z j) : ℂ)) z = 0 := fun z => by
    rcases xt_cases (j := j) hψ.sub z with ⟨g, hg'⟩ | hg'
    · rw [(hg z).1 g hg', gden, DD_site hψ.smooth, DD_site hψ.smooth, if_neg hi, if_neg hi]; simp
    · exact (hg z).2 hg'
  refine ⟨fun b z => ?_, fun z => ?_⟩
  · have h1 := g0 z
    rw [gden] at h1
    have a := sq_nonneg ‖DD 1 i (fun z : Cf N => (rt D ψ (z j) : ℂ)) z‖
    have a' := sq_nonneg ‖DD Complex.I i (fun z : Cf N => (rt D ψ (z j) : ℂ)) z‖
    show DD (dir b) i (fun z : Cf N => (rt D ψ (z j) : ℂ)) z = 0
    cases b
    · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith : ‖DD Complex.I i (fun z : Cf N => (rt D ψ (z j) : ℂ)) z‖ ^ 2 = 0))
    · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith : ‖DD 1 i (fun z : Cf N => (rt D ψ (z j) : ℂ)) z‖ ^ 2 = 0))
  · show lapH i (fun z : Cf N => (rt D ψ (z j) : ℂ)) z = 0
    rcases xt_cases (j := j) hψ.sub z with ⟨g, hg'⟩ | hg'
    · rw [(hl z).1 g hg', lapH_site hψ.smooth, if_neg hi, mul_zero]
    · exact (hl z).2 hg'

/-- Where the cut-off is `1` around the point, its derivatives are `0`. -/
theorem flat (w : Wl c σ D) {U : Set ℂ} (hψ : CutW σ D ψ Kψ U) (h : Inv (fun z : Cf N => rt D ψ (z j)) B) {g : W} {z : Cf N} (hD : g • z j ∈ D) (hU : ((g • z j : ℍ) : ℂ) ∈ U) (i : Fin (N + 1)) : (∀ b, h.gr i b z = 0) ∧ h.lp i z = 0 := by
  have h1 : (fun z : Cf N => (rt D ψ (z j) : ℂ)) =ᶠ[𝓝 z] fun _ => 1 := by
    have o1 : IsOpen {v : Cf N | g • v j ∈ D ∧ ((g • v j : ℍ) : ℂ) ∈ U} := by
      have hc : Continuous fun v : Cf N => g • v j := (continuous_const_smul g).comp (continuous_apply j)
      exact (w.op.preimage hc).inter (hψ.op.preimage (UpperHalfPlane.continuous_coe.comp hc))
    filter_upwards [o1.mem_nhds ⟨hD, hU⟩] with v hv
    rw [rt_of w hψ.site hv.1, hψ.one _ hv.2, Complex.ofReal_one]
  have c1 : C2N fun _ : Cf N => (1 : ℂ) := contDiffOn_const
  refine ⟨fun b => ?_, ?_⟩
  · show DD (dir b) i (fun z : Cf N => (rt D ψ (z j) : ℂ)) z = 0
    rw [DD_congr h1, DD_const]
  · show lapH i (fun z : Cf N => (rt D ψ (z j) : ℂ)) z = 0
    rw [lapH_congr h.smooth c1 h1, lapH_eq c1]
    have e : ∀ v : ℂ, DD v i (fun _ : Cf N => (1 : ℂ)) = fun _ => 0 := fun v => funext fun z => DD_const _ _ _ _
    rw [e, e, DD_const, DD_const]; simp

theorem bmul_zero_fn {w : C(Cf N, ℂ)} {B : ℝ} (hw : ∀ z, ‖w z‖ ≤ B) (h : ∀ z, w z = 0) (x : HU N) : bmul w B hw x = 0 := by
  refine Lp.ext ?_
  filter_upwards [bmul_ae w hw x, Lp.coeFn_zero ℂ 2 (muU N)] with z a b
  rw [a, b, h, zero_mul]; rfl

end other

section cost
variable {L ħ : ℝ} {n : ℕ} {t : ℝ} {ϑ : Cf n → ℝ} {Bϑ : ℝ} {hϑ : Far ϑ Bϑ} {u p : QU n 1} {E f ν : ℝ}
variable {B B' : ℝ} (hj : ∀ j : Fin (n + 1), Inv (fun z : Cf n => rt D χ (z j)) B) (h' : ∀ j i z, ‖(hj j).lp i z‖ ≤ B')
variable {Bf : ℝ} (hk : ∀ j : Fin (n + 1), Inv (fun z : Cf n => fO c D η (z j)) Bf) (cr : Continuous (eO c D η)) {Cc : ℝ}

/-- The current of the gradient of an observable. -/
def gcW {φ : Cf n → ℝ} {B : ℝ} (h : Inv φ B) (u : QU n 1) : ℝ := ∑ i, ∑ b, (⟪bmul (h.gr i b) B (h.grad i b) (embU n 1 u), gradU i b u⟫_ℂ).im

/-- The components of the field of the motion, at every point. -/
def fkk (cr : Continuous (eO c D η)) (hk : ∀ j : Fin (n + 1), Inv (fun z : Cf n => fO c D η (z j)) Bf) (j : Fin (n + 1)) : Bool → C(Cf n, ℂ) := fc c η j cr (hk j)

variable (hcc : ∀ (j : Fin (n + 1)) b z, ‖fkk cr hk j b z‖ ≤ Cc)

/-- The sizes of the derivatives of the cut-off vector, together. -/
theorem w_DU (hkp : 0 < kap L ħ n) (hS : SnU L ħ n t hϑ u p E f ν) : kap L ħ n * ∑ j, ‖dU j (hj j) (hcc j) u‖ ^ 2 ≤ 8 * Cc ^ 2 * B ^ 2 * (E + f) := by
  have B0 : 0 ≤ B := (hj 0).nonneg
  have h1 : ∀ j, ‖dU j (hj j) (hcc j) u‖ ^ 2 ≤ 2 * Cc ^ 2 * (2 * B ^ 2 * ∑ b, ‖gradU j b u‖ ^ 2 + 4 * B ^ 2) := fun j => by
    refine (dU_le j (hj j) (hcc j) u).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h2 : ∀ b, ‖gradU j b ((hj j).mulQ u)‖ ^ 2 ≤ 2 * B ^ 2 * ‖gradU j b u‖ ^ 2 + 2 * B ^ 2 := fun b => by
      have e : gradU j b ((hj j).mulQ u) = bmul (hj j).fn B (hj j).fn_le (gradU j b u) + bmul ((hj j).gr j b) B ((hj j).grad j b) (embU n 1 u) := (hj j).mulQ_grad u j b
      rw [e]
      have a1 := norm_bmul_le (hj j).fn (hj j).fn_le (gradU j b u)
      have a2 := (norm_bmul_le ((hj j).gr j b) ((hj j).grad j b) (embU n 1 u)).trans (mul_le_of_le_one_right B0 hS.unit)
      have a3 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add a1 a2)) 2
      nlinarith [sq_nonneg (B * ‖gradU j b u‖ - B)]
    rw [Fintype.sum_bool, Fintype.sum_bool]
    linarith [h2 true, h2 false]
  have h3 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j) hkp.le
  refine h3.trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have k1 := hS.kin
  have k2 := hS.mass
  have e : kap L ħ n * (2 * Cc ^ 2 * (2 * B ^ 2 * ∑ j, ∑ b, ‖gradU j b u‖ ^ 2 + ((n + 1 : ℕ) : ℝ) * (4 * B ^ 2))) = 4 * Cc ^ 2 * B ^ 2 * (kap L ħ n * ∑ j, ∑ b, ‖gradU j b u‖ ^ 2) + 8 * Cc ^ 2 * B ^ 2 * (kap L ħ n * ((n : ℝ) + 1)) := by push_cast; ring
  rw [e]
  have b1 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 4 * Cc ^ 2 * B ^ 2 by positivity)
  have b2 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ 8 * Cc ^ 2 * B ^ 2 by positivity)
  have E0 : 0 ≤ E := le_trans (mul_nonneg hkp.le (grad_nonneg u)) k1
  have b3 : 0 ≤ 4 * Cc ^ 2 * B ^ 2 * E := by positivity
  linarith

include S

/-- What the cut-off costs at one point. -/
theorem w_cm {e₀ : ℝ} {j : Fin (n + 1)} (near : ∀ z, ϑ z ≠ 1 → ∃ g : W, g • z j ∈ Near c D η U₁ e₀) : ‖(hj j).cm (h' j) u‖ ≤ B' * ‖hϑ.cut (embU n 1 u)‖ + 2 * B * ∑ b, ‖hϑ.cut (gradU j b u)‖ := by
  have hw := S.ct.wl
  have B'0 : 0 ≤ B' := (norm_nonneg _).trans (h' j j fun _ => UpperHalfPlane.I)
  have B0 : 0 ≤ B := (hj j).nonneg
  have z1 : ∀ z, ϑ z ≠ 1 → (∀ b, (hj j).gr j b z = 0) ∧ (hj j).lp j z = 0 := fun z hz => by
    obtain ⟨g, hg⟩ := near z hz
    exact flat hw S.cχ (hj j) hg.1 hg.2.1 j
  have see : ∀ {x : C(Cf n, ℂ)} {b : ℝ} (hx : ∀ z, ‖x z‖ ≤ b), (∀ z, ϑ z ≠ 1 → x z = 0) → ∀ y, ‖bmul x b hx y‖ ≤ b * ‖hϑ.cut y‖ := fun {x b} hx h0 y => by
    have e := off_mul hx hϑ.fn_le_one (fun z hz => by
      have h1 : ϑ z = 1 := by by_contra h; exact hz (h0 z h)
      show (ϑ z : ℂ) = 1; rw [h1, Complex.ofReal_one]) y
    rw [e]; exact norm_bmul_le x hx _
  have e : (hj j).cm (h' j) u = bmul ((hj j).lp j) B' (h' j j) (embU n 1 u) - (2 : ℂ) • ∑ b, bmul ((hj j).gr j b) B ((hj j).grad j b) (gradU j b u) := by
    rw [Inv.cm, sum_apply, Finset.sum_eq_single j (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ j) h]
    · rw [sub_apply, smul_apply, sum_apply]; rfl
    · obtain ⟨o1, o2⟩ := other hw S.ct.one (hj j) hi
      rw [sub_apply, smul_apply, sum_apply]
      have a : ∀ b, (bmul ((hj j).gr i b) B ((hj j).grad i b) ∘L gradU i b) u = 0 := fun b => bmul_zero_fn ((hj j).grad i b) (o1 b) _
      have b : (bmul ((hj j).lp i) B' (h' j i) ∘L embU n 1) u = 0 := bmul_zero_fn (h' j i) o2 _
      rw [b, Finset.sum_eq_zero fun b _ => a b]; simp
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add (see _ (fun z hz => (z1 z hz).2) _) ?_)
  rw [norm_smul, mul_assoc, Finset.mul_sum]
  have n2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [n2]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => see _ (fun z hz => (z1 z hz).1 b) _)) two_pos.le

/-- **The derivative of the cut-off costs only what is far.** -/
theorem w_cut (hkp : 0 < kap L ħ n) (hS : SnU L ħ n t hϑ u p E f ν) (hB' : 0 ≤ B') {a : Fin (n + 1) → ℝ} {H : ℝ} (hH : ∀ j, |a j| ≤ H) {e₀ : ℝ} (near : ∀ j, a j ≠ 0 → ∀ z, ϑ z ≠ 1 → ∃ g : W, g • z j ∈ Near c D η U₁ e₀) :
    |∑ j, a j * (kap L ħ n * (2 * (⟪dU j (hj j) (hcc j) u, (hj j).cm (h' j) u⟫_ℂ).re))| ≤ 2 * H * (√(8 * Cc ^ 2 * B ^ 2 * (E + f)) * √((2 * B' ^ 2 + 16 * B ^ 2) * f)) := by
  have B0 : 0 ≤ B := (hj 0).nonneg
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  obtain ⟨y, hy⟩ : ∃ y : Fin (n + 1) → ℝ, y = fun j => B' * ‖hϑ.cut (embU n 1 u)‖ + 2 * B * ∑ b, ‖hϑ.cut (gradU j b u)‖ := ⟨_, rfl⟩
  have y0 : ∀ j, 0 ≤ y j := fun j => by rw [hy]; have := Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => norm_nonneg (hϑ.cut (gradU j b u)); positivity
  have h1 : ∀ j, |a j * (kap L ħ n * (2 * (⟪dU j (hj j) (hcc j) u, (hj j).cm (h' j) u⟫_ℂ).re))| ≤ 2 * H * (kap L ħ n * (‖dU j (hj j) (hcc j) u‖ * y j)) := fun j => by
    by_cases h0 : a j = 0
    · rw [h0, zero_mul, abs_zero]; have := y0 j; positivity
    have h3 := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (dU j (hj j) (hcc j) u) ((hj j).cm (h' j) u))
    have h4 := h3.trans (mul_le_mul_of_nonneg_left (w_cm S hj h' (hϑ := hϑ) (u := u) (near j h0)) (norm_nonneg _))
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hkp]
    have h5 := mul_le_mul (hH j) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 two_pos.le) hkp.le) (by positivity) H0
    rw [hy]; refine h5.trans (le_of_eq (by ring))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => h1 j).trans ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_cs hkp.le (w_DU hj hk cr hcc hkp hS) ?_) (by positivity)
  have h6 : ∀ j, y j ^ 2 ≤ 2 * B' ^ 2 * ‖hϑ.cut (embU n 1 u)‖ ^ 2 + 16 * B ^ 2 * ∑ b, ‖hϑ.cut (gradU j b u)‖ ^ 2 := fun j => by
    rw [hy]; simp only [Fintype.sum_bool]
    nlinarith [sq_nonneg (B' * ‖hϑ.cut (embU n 1 u)‖ - 2 * B * (‖hϑ.cut (gradU j true u)‖ + ‖hϑ.cut (gradU j false u)‖)), sq_nonneg (B * ‖hϑ.cut (gradU j true u)‖ - B * ‖hϑ.cut (gradU j false u)‖)]
  have h7 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h6 j) hkp.le
  refine h7.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have f0 : 0 ≤ f := (sq_nonneg _).trans hS.far
  have k1 : kap L ħ n * ((n : ℝ) + 1) * ‖hϑ.cut (embU n 1 u)‖ ^ 2 ≤ f := by
    have c1 : ‖hϑ.cut (embU n 1 u)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ((norm_bmul_le _ _ _).trans (by rw [one_mul]; exact hS.unit))
    have c2 : 0 ≤ kap L ħ n * ((n : ℝ) + 1) := by positivity
    exact (mul_le_of_le_one_right c2 c1).trans hS.mass
  have k2 := mul_le_mul_of_nonneg_left hS.fkin (show 0 ≤ 16 * B ^ 2 by positivity)
  have k3 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 2 * B' ^ 2 by positivity)
  push_cast
  linarith

omit S in
/-- **The change of the coupling costs little.** -/
theorem w_p (hL : 0 < L) (hħ : 0 < ħ) (hS : SnU L ħ n t hϑ u p E f ν) {a : Fin (n + 1) → ℝ} {H : ℝ} (hH : ∀ j, |a j| ≤ H) :
    |∑ j, a j * (2 * ħ * (⟪embU n 1 ((hj j).mulQ p), dU j (hj j) (hcc j) u⟫_ℂ).im)| ≤ 2 * H * B * √ν * (√(2 * L) * √(8 * Cc ^ 2 * B ^ 2 * (E + f))) := by
  have B0 : 0 ≤ B := (hj 0).nonneg
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  have hkp := kap_pos hL hħ n
  have pn : ‖embU n 1 p‖ ≤ √ν := Real.le_sqrt_of_sq_le hS.drv
  have h1 : ∀ j, |a j * (2 * ħ * (⟪embU n 1 ((hj j).mulQ p), dU j (hj j) (hcc j) u⟫_ℂ).im)| ≤ 2 * H * B * √ν * (ħ * ‖dU j (hj j) (hcc j) u‖) := fun j => by
    have h3 := (Complex.abs_im_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (embU n 1 ((hj j).mulQ p)) (dU j (hj j) (hcc j) u))
    have h4 : ‖embU n 1 ((hj j).mulQ p)‖ ≤ B * √ν := by rw [(hj j).mulQ_none]; exact (norm_bmul_le _ _ _).trans (mul_le_mul_of_nonneg_left pn B0)
    have h5 := h3.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * ħ)]
    have h6 := mul_le_mul (hH j) (mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * ħ)) (by positivity) H0
    exact h6.trans (le_of_eq (by ring))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => h1 j).trans ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_root hL hħ (w_DU hj hk cr hcc hkp hS)) (by positivity)

/-- The current of the observable less the current along the wall, at one point. -/
theorem w_diff (j : Fin (n + 1)) (u : QU n 1) {Be : ℝ} (hBe : ∀ z, |eO c D η z| ≤ Be) {e₀ : ℝ} (he₀ : 0 ≤ e₀) (near : ∀ z, ϑ z ≠ 1 → ∃ g : W, g • z j ∈ Near c D η U₁ e₀) :
    |gcW (hk j) u - cw j (hj j) (hcc j) u| ≤ (Bf * e₀ * ‖embU n 1 u‖ + Bf * (1 + Be) * ‖hϑ.cut (embU n 1 u)‖) * ∑ b, ‖gradU j b u‖ := by
  have hw := S.ct.wl
  have Bf0 : 0 ≤ Bf := (hk j).nonneg
  have Be0 : 0 ≤ Be := (abs_nonneg _).trans (hBe UpperHalfPlane.I)
  have t01 : ∀ ζ, 0 ≤ rt D χ ζ ∧ rt D χ ζ ≤ 1 := fun ζ => by
    by_cases h : ∃ g : W, g • ζ ∈ D
    · obtain ⟨g, hg⟩ := h; rw [rt_of hw S.ct.one hg]; exact ⟨S.cχ.nonneg _, S.cχ.le_one _⟩
    · rw [rt_not h]; exact ⟨le_rfl, zero_le_one⟩
  have ct := continuous_rt hw S.ct.one
  -- the weight
  let x : Bool → C(Cf n, ℂ) := fun b => ⟨fun z => ((1 - rt D χ (z j) ^ 2 * eO c D η (z j) : ℝ) : ℂ) * (hk j).gr j b z,
    (Complex.continuous_ofReal.comp (continuous_const.sub (((ct.comp (continuous_apply j)).pow 2).mul (cr.comp (continuous_apply j))))).mul ((hk j).gr j b).continuous⟩
  have bx : ∀ b z, ‖x b z‖ ≤ Bf * e₀ + Bf * (1 + Be) * ϑ z := fun b z => by
    have g1 := (hk j).grad j b z
    have hϑ0 := hϑ.nonneg z
    show ‖((_ : ℝ) : ℂ) * (hk j).gr j b z‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    by_cases hz : ϑ z = 1
    · have h1 : |1 - rt D χ (z j) ^ 2 * eO c D η (z j)| ≤ 1 + Be := by
        refine (abs_sub _ _).trans ?_
        rw [abs_one, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have := (mul_le_of_le_one_left (abs_nonneg (eO c D η (z j))) (pow_le_one₀ (t01 (z j)).1 (t01 (z j)).2 (n := 2))).trans (hBe _)
        linarith
      have h2 := mul_le_mul g1 h1 (abs_nonneg _) Bf0
      rw [hz, mul_one]
      have : 0 ≤ Bf * e₀ := by positivity
      exact h2.trans (by linarith)
    · obtain ⟨g, g1', g2, g3, g4⟩ := near z hz
      have y0 : 0 < (g • z j).im ^ 2 := pow_pos (g • z j).im_pos 2
      have h1 : |1 - rt D χ (z j) ^ 2 * eO c D η (z j)| ≤ e₀ := by
        have e1 : eO c D η (z j) = nc c (g • z j : ℍ) / (g • z j).im ^ 2 := by
          rw [eO, rt_of hw (site_rt hw S.cη) g1', g3, one_mul]; rfl
        rw [rt_of hw S.ct.one g1', S.cχ.one _ g2, one_pow, one_mul, e1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ((one_le_div y0).2 (im_sq_le _)))]
        have := (div_le_iff₀ y0).2 g4
        linarith
      have h2 := mul_le_mul g1 h1 (abs_nonneg _) Bf0
      have : 0 ≤ Bf * (1 + Be) * ϑ z := by positivity
      exact h2.trans (by linarith)
  have bx' : ∀ b z, ‖x b z‖ ≤ Bf * e₀ + Bf * (1 + Be) := fun b z => (bx b z).trans (by have := mul_le_mul_of_nonneg_left (hϑ.le_one z) (show 0 ≤ Bf * (1 + Be) by positivity); linarith)
  -- the difference is the product with the weight
  have e : gcW (hk j) u - cw j (hj j) (hcc j) u = ∑ b, (⟪bmul (x b) _ (bx' b) (embU n 1 u), gradU j b u⟫_ℂ).im := by
    have e1 : gcW (hk j) u = ∑ b, (⟪bmul ((hk j).gr j b) Bf ((hk j).grad j b) (embU n 1 u), gradU j b u⟫_ℂ).im := by
      rw [gcW, Finset.sum_eq_single j (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ j) h]
      refine Finset.sum_eq_zero fun b _ => ?_
      exact (congrArg (fun x => (⟪x, gradU i b u⟫_ℂ).im) (bmul_zero_fn ((hk j).grad i b) ((other hw (site_lg hw S.cη) (hk j) hi).1 b) (embU n 1 u))).trans (by simp)
    have e2 : cw j (hj j) (hcc j) u = ∑ b, (⟪bmul (hj j).fn B (hj j).fn_le (bmul (fkk cr hk j b) Cc (hcc j b) (bmul (hj j).fn B (hj j).fn_le (embU n 1 u))), gradU j b u⟫_ℂ).im := by
      rw [cw, dU_eq, inner_sum, Complex.im_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have fr : ∀ z, conj (fkk cr hk j b z) = fkk cr hk j b z := fun z => by
        show conj ((eO c D η (z j) : ℂ) * (hk j).gr j b z) = (eO c D η (z j) : ℂ) * (hk j).gr j b z
        rw [map_mul, Complex.conj_ofReal, (hk j).gr_real]
      have gm : gradU j b ((hj j).mulQ u) = bmul (hj j).fn B (hj j).fn_le (gradU j b u) + bmul ((hj j).gr j b) B ((hj j).grad j b) (embU n 1 u) := (hj j).mulQ_grad u j b
      rw [gm, map_add, inner_add_right, Complex.add_im, (hj j).mulQ_none]
      have z0 : (⟪bmul (hj j).fn B (hj j).fn_le (embU n 1 u), bmul (fkk cr hk j b) Cc (hcc j b) (bmul ((hj j).gr j b) B ((hj j).grad j b) (embU n 1 u))⟫_ℂ).im = 0 := by
        have e3 : ⟪bmul (hj j).fn B (hj j).fn_le (embU n 1 u), bmul (fkk cr hk j b) Cc (hcc j b) (bmul ((hj j).gr j b) B ((hj j).grad j b) (embU n 1 u))⟫_ℂ =
            ∫ z, ((rt D χ (z j) * eO c D η (z j) * ((hk j).gr j b z).re * ((hj j).gr j b z).re * ‖embU n 1 u z‖ ^ 2 : ℝ) : ℂ) ∂muU n := by
          rw [inner_int]
          refine integral_congr_ae ?_
          filter_upwards [bmul_ae (hj j).fn (hj j).fn_le (embU n 1 u), bmul_ae (fkk cr hk j b) (hcc j b) (bmul ((hj j).gr j b) B ((hj j).grad j b) (embU n 1 u)), bmul_ae ((hj j).gr j b) ((hj j).grad j b) (embU n 1 u)] with z a1 a2 a3
          rw [a1, a2, a3]
          have r1 : (hk j).gr j b z = (((hk j).gr j b z).re : ℂ) := (Complex.conj_eq_iff_re.1 ((hk j).gr_real j b z)).symm
          have r2 : (hj j).gr j b z = (((hj j).gr j b z).re : ℂ) := (Complex.conj_eq_iff_re.1 ((hj j).gr_real j b z)).symm
          show conj ((rt D χ (z j) : ℂ) * _) * (((eO c D η (z j) : ℂ) * (hk j).gr j b z) * ((hj j).gr j b z * _)) = _
          rw [r1, r2, map_mul, Complex.conj_ofReal]
          push_cast
          rw [← Complex.conj_mul']; simp only [Complex.ofReal_re]; ring
        rw [e3, integral_complex_ofReal, Complex.ofReal_im]
      rw [z0, add_zero, ← bmul_symm _ (hcc j b) fr, ← bmul_symm _ _ (hj j).fn_real]
    rw [e1, e2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Complex.sub_im, ← inner_sub_left]
    congr 3
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (bmul ((hk j).gr j b) Bf ((hk j).grad j b) (embU n 1 u)) (bmul (hj j).fn B (hj j).fn_le (bmul (fkk cr hk j b) Cc (hcc j b) (bmul (hj j).fn B (hj j).fn_le (embU n 1 u)))),
      bmul_ae ((hk j).gr j b) ((hk j).grad j b) (embU n 1 u), bmul_ae (hj j).fn (hj j).fn_le (bmul (fkk cr hk j b) Cc (hcc j b) (bmul (hj j).fn B (hj j).fn_le (embU n 1 u))), bmul_ae (fkk cr hk j b) (hcc j b) (bmul (hj j).fn B (hj j).fn_le (embU n 1 u)),
      bmul_ae (hj j).fn (hj j).fn_le (embU n 1 u), bmul_ae (x b) (bx' b) (embU n 1 u)] with z a1 a2 a3 a4 a5 a6
    rw [a1, Pi.sub_apply, a2, a3, a4, a5, a6]
    show (hk j).gr j b z * _ - (rt D χ (z j) : ℂ) * (((eO c D η (z j) : ℂ) * (hk j).gr j b z) * ((rt D χ (z j) : ℂ) * _)) = (((1 - rt D χ (z j) ^ 2 * eO c D η (z j) : ℝ) : ℂ) * (hk j).gr j b z) * _
    push_cast; ring
  have nx : ∀ b, ‖bmul (x b) _ (bx' b) (embU n 1 u)‖ ≤ Bf * e₀ * ‖embU n 1 u‖ + Bf * (1 + Be) * ‖hϑ.cut (embU n 1 u)‖ := fun b => by
    have h1 : ‖bmul (x b) _ (bx' b) (embU n 1 u)‖ ≤ ‖((Bf * e₀ : ℝ) : ℂ) • embU n 1 u + ((Bf * (1 + Be) : ℝ) : ℂ) • hϑ.cut (embU n 1 u)‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [bmul_ae (x b) (bx' b) (embU n 1 u), Lp.coeFn_add (((Bf * e₀ : ℝ) : ℂ) • embU n 1 u) (((Bf * (1 + Be) : ℝ) : ℂ) • hϑ.cut (embU n 1 u)), Lp.coeFn_smul ((Bf * e₀ : ℝ) : ℂ) (embU n 1 u), Lp.coeFn_smul ((Bf * (1 + Be) : ℝ) : ℂ) (hϑ.cut (embU n 1 u)), hϑ.cut_ae (embU n 1 u)] with z a1 a2 a3 a4 a5
      rw [a1, a2, Pi.add_apply, a3, a4, Pi.smul_apply, Pi.smul_apply, a5, smul_eq_mul, smul_eq_mul, norm_mul]
      have e3 : ((Bf * e₀ : ℝ) : ℂ) * embU n 1 u z + ((Bf * (1 + Be) : ℝ) : ℂ) * ((ϑ z : ℂ) * embU n 1 u z) = ((Bf * e₀ + Bf * (1 + Be) * ϑ z : ℝ) : ℂ) * embU n 1 u z := by push_cast; ring
      have h0 := hϑ.nonneg z
      rw [e3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (bx b z) (norm_nonneg _)
    refine h1.trans ((norm_add_le _ _).trans ?_)
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  rw [e, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  exact (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (nx b) (norm_nonneg _)))

/-- **The current along the wall is that of the observable.** -/
theorem w_vel (hL : 0 < L) (hħ : 0 < ħ) (hS : SnU L ħ n t hϑ u p E f ν) {a : Fin (n + 1) → ℝ} {H : ℝ} (hH : ∀ j, |a j| ≤ H) {Be : ℝ} (hBe : ∀ z, |eO c D η z| ≤ Be) {e₀ : ℝ} (he₀ : 0 ≤ e₀) (near : ∀ j, a j ≠ 0 → ∀ z, ϑ z ≠ 1 → ∃ g : W, g • z j ∈ Near c D η U₁ e₀) :
    |∑ j, a j * (ħ * (gcW (hk j) u - cw j (hj j) (hcc j) u))| ≤ H * (Bf * e₀ + Bf * (1 + Be) * √f) * (√(2 * L) * √(2 * E)) := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  have Bf0 : 0 ≤ Bf := (hk 0).nonneg
  have Be0 : 0 ≤ Be := (abs_nonneg _).trans (hBe UpperHalfPlane.I)
  have fn : ‖hϑ.cut (embU n 1 u)‖ ≤ √f := Real.le_sqrt_of_sq_le hS.far
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Bf * e₀ + Bf * (1 + Be) * √f := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  have h1 : ∀ j, |a j * (ħ * (gcW (hk j) u - cw j (hj j) (hcc j) u))| ≤ H * Z * (ħ * ∑ b, ‖gradU j b u‖) := fun j => by
    have g0 : 0 ≤ ∑ b, ‖gradU j b u‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    by_cases h0 : a j = 0
    · rw [h0, zero_mul, abs_zero]; positivity
    have h2 := w_diff S hj hk cr hcc (hϑ := hϑ) j u hBe he₀ (near j h0)
    have h3 : Bf * e₀ * ‖embU n 1 u‖ + Bf * (1 + Be) * ‖hϑ.cut (embU n 1 u)‖ ≤ Z := by
      rw [hZ]; exact add_le_add (mul_le_of_le_one_right (by positivity) hS.unit) (mul_le_mul_of_nonneg_left fn (by positivity))
    have h4 := h2.trans (mul_le_mul_of_nonneg_right h3 g0)
    rw [abs_mul, abs_mul, abs_of_pos hħ]
    have h5 := mul_le_mul (hH j) (mul_le_mul_of_nonneg_left h4 hħ.le) (by positivity) H0
    exact h5.trans (le_of_eq (by ring))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => h1 j).trans ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum, hZ]
  refine mul_le_mul_of_nonneg_left (sum_root hL hħ ?_) (by rw [← hZ]; positivity)
  have hkp := kap_pos hL hħ n
  have h6 : ∀ j, (∑ b, ‖gradU j b u‖) ^ 2 ≤ 2 * ∑ b, ‖gradU j b u‖ ^ 2 := fun j => by
    simp only [Fintype.sum_bool]; nlinarith [sq_nonneg (‖gradU j true u‖ - ‖gradU j false u‖)]
  have h7 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h6 j) hkp.le
  rw [← Finset.mul_sum] at h7
  have := hS.kin
  linarith

end cost

end RH.GravityLaw.OnTheWall

#print axioms RH.GravityLaw.OnTheWall.w_cut
#print axioms RH.GravityLaw.OnTheWall.w_p
#print axioms RH.GravityLaw.OnTheWall.w_vel
