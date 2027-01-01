import Vendor.Whole.Dec31.UnfoldedOnly.Mult
import Vendor.Whole.Dec30.EinsteinLimit.OnlyFluxBond

/-!
# The smoothed states of the lattice, and the part far from a set

Third file of the second half of Root II on the unfolded lattice.

* `sysU`: the lattice with Planck's constant `ħ` as a form that depends on the time. `kap L ħ n = ħ² (n + 1)/(2L)`, the unit of the energies.
* `smU μ t y = (1 + S/μ)⁻¹ y`, `S` the Hamiltonian in the units of the classical lattice. `smU_bounds`: its energy is at most that of `y`, `μ ‖y − u‖² ≤ E + κ`, and the term from the change of the coupling has `μ ‖p‖² ≤ E + κ`.
* **`far_bound`**: for every function `φ` that a common relabelling does not change, `κ en(φu) + (μ/2)‖φu‖² ≤ (μ/2)‖φy‖² + κ ∑‖∇φ u‖²`. So where the state is small, the smoothed state is small together with its energy.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.EinsteinLimit (dens₀)

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real

/-- The coupling of the lattice at the time `t`. -/
def epl (ħ t : ℝ) : ℝ := Real.exp (-2 * t) / ħ ^ 2

theorem eps_eq {ħ : ℝ} (hħ : 0 < ħ) (n : ℕ) (t : ℝ) : eps (gRen (fun _ _ => 1) ħ) n t = epl ħ t := by
  rw [gRen_eps n (by simpa using hħ.le), mul_one, epl]

theorem rate_eq {ħ L : ℝ} (hħ : 0 < ħ) (hL : 0 < L) (n : ℕ) (t : ℝ) : rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t = ħ * dens₀ L n := by
  rw [gRen_rate n (by simpa using hħ) hL, dens₀]; ring

theorem epl_pos {ħ : ℝ} (hħ : 0 < ħ) (t : ℝ) : 0 < epl ħ t := by unfold epl; positivity

theorem hasDerivAt_epl (ħ t : ℝ) : HasDerivAt (epl ħ) (-2 * epl ħ t) t := by
  have h := ((((hasDerivAt_id t).const_mul (-2)).exp).div_const (ħ ^ 2))
  refine h.congr_deriv ?_
  simp only [epl, id, mul_one]
  ring

theorem dens_pos {L : ℝ} (hL : 0 < L) (n : ℕ) : 0 < dens₀ L n := by unfold dens₀; positivity

/-- **The unfolded lattice with Planck's constant `ħ`** as a form that depends on the time. -/
def sysU {L ħ : ℝ} (hL : 0 < L) (hħ : 0 < ħ) (n : ℕ) : FSys (QU n 1) (HU n) :=
  unfoldedSys L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (fun t => -2 * epl ħ t)
    (fun t => by rw [show eps (gRen (fun _ _ => 1) ħ) n = epl ħ from funext (eps_eq hħ n)]; exact hasDerivAt_epl ħ t)
    (by unfold epl; fun_prop) (fun t => by rw [eps_eq hħ]; exact epl_pos hħ t)
    (by rw [show rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n = fun _ => ħ * dens₀ L n from funext (rate_eq hħ hL n)]; exact continuous_const)

variable {L ħ : ℝ} (hL : 0 < L) (hħ : 0 < ħ) {n : ℕ}

theorem sysU_r (t : ℝ) : (sysU hL hħ n).r t = ħ * dens₀ L n := rate_eq hħ hL n t

theorem sysU_form (t : ℝ) (u v : QU n 1) : ⟪u, (sysU hL hħ n).M t v⟫_ℂ = ⟪embU n 1 u, embU n 1 v⟫_ℂ + frm (epl ħ t) u v := by
  have h : (sysU hL hħ n).M t = pert (coupB n) (epl ħ t - 1) := by
    show pert (coupB n) (eps (gRen (fun _ _ => 1) ħ) n t - 1) = _
    rw [eps_eq hħ]
  rw [h, inner_MM]

theorem re_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

theorem sysU_self (t : ℝ) (u : QU n 1) : (⟪u, (sysU hL hħ n).M t u⟫_ℂ).re = ‖embU n 1 u‖ ^ 2 + en (epl ħ t) u := by
  rw [sysU_form, frm_self, Complex.add_re, re_sq, Complex.ofReal_re]

/-- The unit of the energies. -/
def kap (L ħ : ℝ) (n : ℕ) : ℝ := ħ ^ 2 * dens₀ L n

include hL hħ in
theorem kap_pos (n : ℕ) : 0 < kap L ħ n := by have := dens_pos hL n; unfold kap; positivity

/-- **The smoothed state**, `(1 + S/μ)⁻¹ y` with `S` the Hamiltonian in the units of the classical lattice. -/
def smU (μ t : ℝ) (y : HU n) : QU n 1 := (sysU hL hħ n).sm (μ / kap L ħ n) t y

/-- The term from the change of the coupling. -/
def dsU (μ t : ℝ) (u : QU n 1) : QU n 1 := (sysU hL hħ n).dsm (μ / kap L ħ n) t u

/-- The equation of the smoothed state. -/
theorem smU_eq {μ : ℝ} (hμ : 0 < μ) (t : ℝ) (y : HU n) (v : QU n 1) :
    kap L ħ n * (⟪embU n 1 v, embU n 1 (smU hL hħ μ t y)⟫_ℂ + frm (epl ħ t) v (smU hL hħ μ t y)) = μ * ⟪embU n 1 v, y - embU n 1 (smU hL hħ μ t y)⟫_ℂ := by
  have hk := kap_pos hL hħ n
  have h := (sysU hL hħ n).sm_eq (Λ := μ / kap L ħ n) (by positivity) t y v
  rw [sysU_form] at h
  have h' : ⟪embU n 1 v, embU n 1 (smU hL hħ μ t y)⟫_ℂ + frm (epl ħ t) v (smU hL hħ μ t y) = ((μ / kap L ħ n : ℝ) : ℂ) * ⟪embU n 1 v, y - embU n 1 (smU hL hħ μ t y)⟫_ℂ := h
  rw [h', ← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hk.ne']

theorem sysU_B (v : QU n 1) : (⟪v, (sysU hL hħ n).B v⟫_ℂ).re = ∑ i, ‖gapC n i v‖ ^ 2 := re_coupB v

theorem sysU_dε (t : ℝ) : |(sysU hL hħ n).ε' t| = 2 * epl ħ t := by
  show |-2 * epl ħ t| = _
  rw [abs_mul, abs_of_pos (epl_pos hħ t), abs_neg, abs_two]

theorem grad_nonneg (v : QU n 1) : 0 ≤ ∑ i, ∑ b, ‖gradU i b v‖ ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

theorem dsU_le {μ : ℝ} (hΛ : 0 < μ / kap L ħ n) (t : ℝ) (u : QU n 1) : μ / kap L ħ n * ‖embU n 1 (dsU hL hħ μ t u)‖ ^ 2 ≤ en (epl ħ t) u := by
  have h6 := (sysU hL hħ n).norm_dsm hΛ.le t u (fun v => by rw [sysU_B]; exact Finset.sum_nonneg fun _ _ => by positivity) fun v => by
    rw [sysU_B, sysU_self, sysU_dε, en]
    have a1 := grad_nonneg v
    have a2 := sq_nonneg ‖embU n 1 v‖
    linarith
  rw [sysU_B, sysU_dε] at h6
  refine h6.trans ?_
  have a1 := grad_nonneg u
  rw [en]
  linarith

/-- **The bounds of the smoothed state.** -/
theorem smU_bounds {μ E : ℝ} (hμ : 0 < μ) (t : ℝ) {q : QU n 1} (hq : ‖embU n 1 q‖ ≤ 1) (hE : kap L ħ n * en (epl ħ t) q ≤ E) :
    ‖embU n 1 (smU hL hħ μ t (embU n 1 q))‖ ≤ 1 ∧ kap L ħ n * en (epl ħ t) (smU hL hħ μ t (embU n 1 q)) ≤ E + kap L ħ n ∧
      μ * ‖embU n 1 q - embU n 1 (smU hL hħ μ t (embU n 1 q))‖ ^ 2 ≤ E + kap L ħ n ∧ μ * ‖embU n 1 (dsU hL hħ μ t (smU hL hħ μ t (embU n 1 q)))‖ ^ 2 ≤ E + kap L ħ n := by
  have hk := kap_pos hL hħ n
  have hε := epl_pos hħ t
  have hΛ : 0 < μ / kap L ħ n := by positivity
  obtain ⟨u, hu⟩ : ∃ u, u = smU hL hħ μ t (embU n 1 q) := ⟨_, rfl⟩
  have h1 := (sysU hL hħ n).norm_sm_le hΛ t (embU n 1 q)
  have h2 := (sysU hL hħ n).sm_form hΛ.le t q
  have h2 : (⟪u, (sysU hL hħ n).M t u⟫_ℂ).re + μ / kap L ħ n * ‖embU n 1 q - embU n 1 u‖ ^ 2 ≤ (⟪q, (sysU hL hħ n).M t q⟫_ℂ).re := by rw [hu]; exact h2
  rw [sysU_self, sysU_self] at h2
  have h3 : ‖embU n 1 q‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hq
  have h4 : en (epl ħ t) u + μ / kap L ħ n * ‖embU n 1 q - embU n 1 u‖ ^ 2 ≤ en (epl ħ t) q + 1 := by nlinarith [sq_nonneg ‖embU n 1 u‖]
  have h5 := mul_le_mul_of_nonneg_left h4 hk.le
  have e1 : kap L ħ n * (en (epl ħ t) u + μ / kap L ħ n * ‖embU n 1 q - embU n 1 u‖ ^ 2) = kap L ħ n * en (epl ħ t) u + μ * ‖embU n 1 q - embU n 1 u‖ ^ 2 := by field_simp
  rw [e1] at h5
  have p1 : 0 ≤ kap L ħ n * en (epl ħ t) u := mul_nonneg hk.le (en_nonneg hε.le u)
  have p2 : 0 ≤ μ * ‖embU n 1 q - embU n 1 u‖ ^ 2 := by positivity
  have h7 := dsU_le hL hħ hΛ t u
  have h8 := mul_le_mul_of_nonneg_left h7 hk.le
  have e2 : kap L ħ n * (μ / kap L ħ n * ‖embU n 1 (dsU hL hħ μ t u)‖ ^ 2) = μ * ‖embU n 1 (dsU hL hħ μ t u)‖ ^ 2 := by field_simp
  rw [e2] at h8
  rw [← hu]
  exact ⟨by rw [hu]; exact h1.trans hq, by linarith, by linarith, by linarith⟩

/-- **Where the state is small, the smoothed state is small together with its energy.** -/
theorem far_bound {μ : ℝ} (hμ : 0 < μ) (t : ℝ) (y : HU n) {φ : Cf n → ℝ} {B : ℝ} (h : Inv φ B) :
    kap L ħ n * en (epl ħ t) (h.mulQ (smU hL hħ μ t y)) + μ / 2 * ‖embU n 1 (h.mulQ (smU hL hħ μ t y))‖ ^ 2 ≤
      μ / 2 * ‖bmul h.fn B h.fn_le y‖ ^ 2 + kap L ħ n * ∑ i, ∑ b, ‖bmul (h.gr i b) B (h.grad i b) (embU n 1 (smU hL hħ μ t y))‖ ^ 2 := by
  have hk := kap_pos hL hħ n
  obtain ⟨u, hu⟩ : ∃ u, u = smU hL hħ μ t y := ⟨_, rfl⟩
  have h1 := smU_eq hL hħ hμ t y (h.mulQ (h.mulQ u))
  rw [← hu] at h1 ⊢
  have h2 := congrArg Complex.re h1
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re, frm_sq] at h2
  have e1 : ∀ x : HU n, ⟪embU n 1 (h.mulQ (h.mulQ u)), x⟫_ℂ = ⟪embU n 1 (h.mulQ u), bmul h.fn B h.fn_le x⟫_ℂ := fun x => by
    rw [h.mulQ_none, bmul_symm _ _ h.fn_real]
  rw [e1, e1, map_sub, ← h.mulQ_none u, inner_sub_right, Complex.sub_re, re_sq] at h2
  have h3 : (⟪embU n 1 (h.mulQ u), bmul h.fn B h.fn_le y⟫_ℂ).re ≤ ‖embU n 1 (h.mulQ u)‖ * ‖bmul h.fn B h.fn_le y‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h4 := mul_le_mul_of_nonneg_left h3 hμ.le
  have h5 : 0 ≤ kap L ħ n * ‖embU n 1 (h.mulQ u)‖ ^ 2 := by positivity
  have h6 := mul_nonneg hμ.le (sq_nonneg (‖embU n 1 (h.mulQ u)‖ - ‖bmul h.fn B h.fn_le y‖))
  nlinarith

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.smU_bounds
#print axioms RH.GravityLaw.UnfoldedOnly.far_bound
