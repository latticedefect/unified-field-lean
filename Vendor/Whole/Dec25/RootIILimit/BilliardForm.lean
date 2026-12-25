import Vendor.Whole.Dec25.RootIILimit.Existence
import Vendor.Whole.Dec25.RootIILimit.TimesPhase

/-!
# The energy of the states made by insertions, at every time, with constants that do not depend on the number of points

* `Sys.exists_form_all`: when the coupling decreases and the second form is at most `c` times the first, the evolution from any time `s` to any time `t`, later **or
  earlier**, multiplies the square of the form norm by at most `e^{c ε(t)} (1 + c ε(s))`. `Decouple.Sys.exists_form_forward` is the case `s ≤ t`, with an operator norm;
  `Sys.exists_form` (`FlowUnique.lean`) has a constant from compactness, about which nothing is said when `n` changes.
* `flow_form`: for the Gowdy lattices the constant is at most `e^{e^{−2t}/z²} (1 + e^{−2s}/z²)` as soon as `ħ Z ħ n ≥ z > 0`: no number of points in it.
  The numbers of points for which that bound is asked are those of a set `S`, so that the results can be used along a subsequence of lattices.
* **`act_form`**: for insertions with `Slope C` uniformly in `n`, every state made by insertions has the square of its form norm at most `C_w (n + 1)`. This is the total
  energy, the zero-point energy counted in it. (`TimesEnergy.UniformEnergy` asks about the energy above the lowest one, times the rate: that is not claimed here.)

Used by name: `Sys.exists_of_bounded`, `latSys`, `weakAt_of_flow`, `Sys.eq_V`, `gRen_data` (`FlowUnique.lean`), `energy_deriv` (`Root/Galerkin.lean`), `coupOp_le`
(`ManyPoints/Coupling.lean`), `lamN_bounds`, `lam_le_evN`, `IsGround.energy` (`ManyPoints/`), `phase_form`, `smear_cost` (`TimesPhase.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.Root.Sys

open Set Filter RH.GravityLaw.ManyPoints

open scoped Topology InnerProductSpace

universe w

variable {Q : Type*} {H : Type w} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (Y : Sys Q H)

/-- **The form norm along the evolution, forward and backward in the time**, for a decreasing coupling. -/
theorem exists_form_all (hε' : ∀ t, Y.ε' t ≤ 0) {c : ℝ} (hc : 0 ≤ c) (hB : ∀ q, (⟪q, Y.B q⟫_ℂ).re ≤ c * ‖q‖ ^ 2) (s t : ℝ) (q : Q) :
    ∃ q', Y.j.emb q' = Y.V t s (Y.j.emb q) ∧ ‖q'‖ ^ 2 ≤ Real.exp (c * Y.ε t) * (1 + c * Y.ε s) * ‖q‖ ^ 2 := by
  set K := Real.exp (c * Y.ε t) * (1 + c * Y.ε s) * ‖q‖ ^ 2 with hK
  have ns := Y.nε s
  have nt := Y.nε t
  have h0 : 0 ≤ K := by positivity
  obtain ⟨q', h1, h2⟩ := Y.exists_of_bounded (Y.V t s (Y.j.emb q)) (C := √K) fun M => by
    refine le_of_tendsto (((Y.J M).continuous.tendsto _).comp (Y.lim_spec t s (Y.j.emb q))).norm ?_
    have hM : ∀ᶠ N : ℕ in (ulf : Filter ℕ), M ≤ N := ulf_le (eventually_ge_atTop M)
    filter_upwards [ev_mem t, ev_mem s, hM] with N htN hsN hMN
    rw [Function.comp_apply, ← Y.J_P_le hMN]
    refine (Y.norm_J_emb M _).trans (Real.le_sqrt_of_sq_le ?_)
    have hu : Solves (Y.A N) N (Y.sol N s (Y.j.emb q)) := sol_solves hsN _
    set E : ℝ → ℝ := fun t => (⟪Y.J N (Y.sol N s (Y.j.emb q) t), Y.M t (Y.J N (Y.sol N s (Y.j.emb q) t))⟫_ℂ).re with hE
    have hEw : ∀ r, ‖Y.J N (Y.sol N s (Y.j.emb q) r)‖ ^ 2 ≤ E r := fun r => norm_sq_le_inner (Y.oneM r) _
    have hE0 : ∀ r, 0 ≤ E r := fun r => (sq_nonneg _).trans (hEw r)
    have hs0 : E s ≤ (1 + c * Y.ε s) * ‖q‖ ^ 2 := by
      simp only [hE]
      rw [sol_start hsN, re_inner_pert]
      have h4 := pow_le_pow_left₀ (norm_nonneg _) (Y.norm_J_emb N q) 2
      have h5 := mul_le_mul_of_nonneg_left (hB (Y.J N (Y.j.emb q))) ns
      have h6 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hc ns)
      nlinarith
    have hfin : E t ≤ Real.exp (c * Y.ε t) * E s := by
      rcases le_total s t with hst | hst
      · have h3 : AntitoneOn E (Icc (-(N : ℝ)) N) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (fun t ht => (energy_deriv hu ht).continuousWithinAt)
            (fun t ht => (energy_deriv hu (interior_subset ht)).mono interior_subset)
            fun t _ => mul_nonpos_of_nonpos_of_nonneg (hε' t) (Y.posB.re_inner_nonneg_right _)
        exact (h3 hsN htN hst).trans (le_mul_of_one_le_left (hE0 s) (Real.one_le_exp (mul_nonneg hc nt)))
      · have hd : ∀ r ∈ Icc (-(N : ℝ)) N, HasDerivWithinAt (fun r => Real.exp (-c * Y.ε r) * E r)
            (Real.exp (-c * Y.ε r) * (-c * Y.ε' r) * E r + Real.exp (-c * Y.ε r) *
              (Y.ε' r * (⟪Y.J N (Y.sol N s (Y.j.emb q) r), Y.B (Y.J N (Y.sol N s (Y.j.emb q) r))⟫_ℂ).re)) (Icc (-(N : ℝ)) N) r := fun r hr =>
          (((Y.dε r).const_mul (-c)).exp.hasDerivWithinAt).mul (energy_deriv hu hr)
        have h3 : MonotoneOn (fun r => Real.exp (-c * Y.ε r) * E r) (Icc (-(N : ℝ)) N) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (fun r hr => (hd r hr).continuousWithinAt)
            (fun r hr => (hd r (interior_subset hr)).mono interior_subset) fun r _ => by
              have k1 := hB (Y.J N (Y.sol N s (Y.j.emb q) r))
              have k2 := mul_le_mul_of_nonneg_left (hEw r) hc
              have k3 := hε' r
              have k4 := Real.exp_pos (-c * Y.ε r)
              have k5 : Real.exp (-c * Y.ε r) * (-c * Y.ε' r) * E r + Real.exp (-c * Y.ε r) *
                  (Y.ε' r * (⟪Y.J N (Y.sol N s (Y.j.emb q) r), Y.B (Y.J N (Y.sol N s (Y.j.emb q) r))⟫_ℂ).re) =
                  Real.exp (-c * Y.ε r) * (-Y.ε' r * (c * E r - (⟪Y.J N (Y.sol N s (Y.j.emb q) r), Y.B (Y.J N (Y.sol N s (Y.j.emb q) r))⟫_ℂ).re)) := by ring
              rw [k5]
              exact mul_nonneg k4.le (mul_nonneg (neg_nonneg.2 k3) (by linarith))
        have h4 := h3 htN hsN hst
        beta_reduce at h4
        have h5 : Real.exp (c * Y.ε t) * Real.exp (-c * Y.ε t) = 1 := by rw [← Real.exp_add]; simp
        have h6 : Real.exp (-c * Y.ε s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        calc E t = Real.exp (c * Y.ε t) * (Real.exp (-c * Y.ε t) * E t) := by rw [← mul_assoc, h5, one_mul]
          _ ≤ Real.exp (c * Y.ε t) * (Real.exp (-c * Y.ε s) * E s) := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
          _ ≤ Real.exp (c * Y.ε t) * (1 * E s) := by have := hE0 s; gcongr
          _ = _ := by rw [one_mul]
    calc _ ≤ E t := hEw t
      _ ≤ Real.exp (c * Y.ε t) * E s := hfin
      _ ≤ Real.exp (c * Y.ε t) * ((1 + c * Y.ε s) * ‖q‖ ^ 2) := by gcongr
      _ = K := by rw [hK, mul_assoc]
  exact ⟨q', h1, by rw [← Real.sq_sqrt h0]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2⟩

end RH.GravityLaw.Root.Sys

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal Real

variable {L : ℝ}

/-- The coupling is at most the form. -/
theorem coupOp_le_one (N : ℕ) (u : QN N) : (⟪u, coupOp N u⟫_ℂ).re ≤ 1 * ‖u‖ ^ 2 := by
  have h1 := coupOp_le u
  have h2 : 1 / π ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have h3 : ‖embN N u‖ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (embN_contr u) 2
  have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 h3)
  linarith [sq_nonneg ‖embN N u‖]

/-- The factor of the form norm between two times. -/
def formK (z s t : ℝ) : ℝ := Real.exp (Real.exp (-2 * t) / z ^ 2) * (1 + Real.exp (-2 * s) / z ^ 2)

theorem formK_pos (z s t : ℝ) : 0 < formK z s t := by unfold formK; positivity

/-- From a time after `0` on, starting at `0`, the factor is bounded. -/
theorem formK_le (z : ℝ) {t : ℝ} (ht : 0 ≤ t) : formK z 0 t ≤ formK z 0 0 := by
  have h : Real.exp (-2 * t) ≤ Real.exp (-2 * 0) := Real.exp_le_exp.2 (by linarith)
  unfold formK
  gcongr

variable (T : WaveSystem ℕ)

section flow

variable {Z : ℝ → ℕ → ℝ} {ħ z : ℝ} (hz : 0 < z) (hL : 0 < L)
include T hz hL

/-- **The form norm along the Gowdy lattices**, forward and backward, with a factor in which the number of points does not enter. -/
theorem flow_form {n : ℕ} (hn : z ≤ ħ * Z ħ n) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V) (s t : ℝ) (q : QN (n + 1)) :
    ∃ q', embN (n + 1) q' = V t s (embN (n + 1) q) ∧ ‖q'‖ ^ 2 ≤ formK z s t * ‖q‖ ^ 2 := by
  have hn0 := hz.trans_le hn
  set Y := latSys T L (gRen Z ħ) (cCl ħ) n (gRen_data n hn0 hL).1 (gRen_data n hn0 hL).2.1 (gRen_data n hn0 hL).2.2 with hY
  obtain ⟨C, hC⟩ := exists_coupC (n + 1)
  have hVY : V t s = Y.V t s := Y.eq_V C hC hV.refl hV.continuous (weakAt_of_flow T _ _ _ hV C hC) t s
  obtain ⟨q', h1, h2⟩ := Y.exists_form_all (fun t => by
    show -2 * Real.exp (-2 * t) / (ħ * Z ħ n) ^ 2 ≤ 0
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.exp_pos (-2 * t)]) (by positivity)) zero_le_one (coupOp_le_one (n + 1)) s t q
  refine ⟨q', by rw [hVY]; exact h1, h2.trans ?_⟩
  have he : ∀ r, Y.ε r ≤ Real.exp (-2 * r) / z ^ 2 := fun r => by
    show eps (gRen Z ħ) n r ≤ _
    rw [gRen_eps n hn0.le]
    gcongr
  have e1 := he s
  have e2 := he t
  have e3 := Y.nε s
  rw [one_mul, one_mul, formK]
  gcongr

variable {S : Set ℕ} (hn : ∀ n ∈ S, z ≤ ħ * Z ħ n) {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n))
  {A : ℝ → ℕ → ℕ → Obs} (hA : ∀ τ v, ∃ C, ∀ n, Slope C (A τ n v))
include hn

/-- The state of lowest energy of the time `0`. -/
theorem vac_form : ∃ C : ℝ, 0 ≤ C ∧ ∀ n ∈ S, ∃ q, embN (n + 1) q = vac0 T (gRen Z ħ) n () ∧ ‖q‖ ^ 2 ≤ C * ((n : ℝ) + 1) := by
  have hev := T.ev_pos 0
  refine ⟨1 + (1 + 1 / z ^ 2) * T.ev 0, by positivity, fun n hS => ?_⟩
  have hn0 := hz.trans_le (hn n hS)
  have hε := eps_nonneg (gRen Z ħ) n 0
  obtain ⟨q, h1, h2⟩ := isGround_vac T (n + 1) hε
  refine ⟨q, h1, ?_⟩
  have h3 := IsGround.energy h1 h2
  rw [h1, norm_vac, one_pow, mul_one] at h3
  have h4 : ‖q‖ ^ 2 ≤ (⟪q, formM (n + 1) (eps (gRen Z ħ) n 0) q⟫_ℂ).re := norm_sq_le_inner (one_le_formM (n + 1) hε) q
  have h5 := (lamN_bounds T (n + 1) le_rfl hε 0).2
  rw [sub_zero] at h5
  have h6 : lamN T (n + 1) 0 0 ≤ ((n : ℝ) + 1) * T.ev 0 := by
    refine (lam_le_evN T (n + 1) fun _ => 0).trans (le_of_eq ?_)
    rw [WaveSystem.evN, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h7 : eps (gRen Z ħ) n 0 ≤ 1 / z ^ 2 := by
    rw [gRen_eps n hn0.le, mul_zero, Real.exp_zero]
    have := hn n hS
    gcongr
  have h8 : 1 / π ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have h9 : 0 ≤ lamN T (n + 1) 0 0 := lam_nonneg T n hn0 hL
  have h10 : 1 / π ^ 2 * eps (gRen Z ħ) n 0 ≤ 1 / z ^ 2 := (mul_le_of_le_one_left hε h8).trans h7
  calc ‖q‖ ^ 2 ≤ 1 + (1 + 1 / π ^ 2 * eps (gRen Z ħ) n 0) * lamN T (n + 1) 0 0 := by linarith
    _ ≤ 1 + (1 + 1 / z ^ 2) * (((n : ℝ) + 1) * T.ev 0) := by gcongr
    _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) n]

include hA in
/-- One exponential of a field. -/
theorem phase_bound (τ : ℝ) (v : ℕ) (h : Test L) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n (q : QN (n + 1)), ∃ q', embN (n + 1) q' = phaseU (smear L (A τ) n v h) (embN (n + 1) q) ∧
    ‖q'‖ ^ 2 ≤ K * ‖q‖ ^ 2 := by
  obtain ⟨C, hC⟩ := hA τ v
  obtain ⟨b, hb0, hb⟩ := test_bound hL h
  refine ⟨2 + 2 * (2 * C ^ 2 * (L ^ 2 * b ^ 2)), by positivity, fun n q => ?_⟩
  obtain ⟨m, m', h1, h2, h3⟩ := phase_form T (hC n) (wgt L n h) (smear L (A τ) n v h) fun x => smear_apply L (A τ) n v h x
  refine ⟨m q, h1 q, ?_⟩
  have k1 := h3 0 q
  simp only [re_inner_pert, zero_mul, add_zero] at k1
  have k2 : ∑ i, wgt L n h i ^ 2 ≤ L ^ 2 * b ^ 2 := by
    have k3 := smear_cost n h hb
    have k4 := Finset.sum_nonneg fun (i : Fin (n + 1)) (_ : i ∈ Finset.univ) => sq_nonneg (wgt L n h i)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have k5 : ‖embN (n + 1) q‖ ^ 2 ≤ ‖q‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (embN_contr q) 2
  have k6 : 2 * (2 * C ^ 2 * ∑ i, wgt L n h i ^ 2) * ‖embN (n + 1) q‖ ^ 2 ≤ 2 * (2 * C ^ 2 * (L ^ 2 * b ^ 2)) * ‖q‖ ^ 2 := by gcongr
  nlinarith [sq_nonneg ‖m' q‖]

include hV hA in
/-- **The energy of the states made by insertions** is at most a multiple of the number of points. -/
theorem act_form (w : List (Insertion L)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n ∈ S, ∃ q, embN (n + 1) q = act n A (V n) (vac0 T (gRen Z ħ) n ()) w ∧ ‖q‖ ^ 2 ≤ C * ((n : ℝ) + 1) := by
  induction w with
  | nil => exact vac_form T hz hL hn
  | cons a w ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨K, hK0, hK⟩ := phase_bound T hz hL hn hA a.1 a.2.1 a.2.2
    have p1 := formK_pos z 0 a.1
    have p2 := formK_pos z a.1 0
    refine ⟨formK z a.1 0 * (K * (formK z 0 a.1 * C)), by positivity, fun n hS => ?_⟩
    obtain ⟨q, h1, h2⟩ := hC n hS
    obtain ⟨q₁, h3, h4⟩ := flow_form T hz hL (hn n hS) (hV n) 0 a.1 q
    obtain ⟨q₂, h5, h6⟩ := hK n q₁
    obtain ⟨q₃, h7, h8⟩ := flow_form T hz hL (hn n hS) (hV n) a.1 0 q₂
    refine ⟨q₃, by rw [h7, h5, h3, h1]; rfl, ?_⟩
    calc ‖q₃‖ ^ 2 ≤ formK z a.1 0 * (K * (formK z 0 a.1 * (C * ((n : ℝ) + 1)))) := by
          refine h8.trans (mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_left (h4.trans ?_) hK0)) p2.le)
          exact mul_le_mul_of_nonneg_left h2 p1.le
      _ = _ := by ring

end flow

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.Root.Sys.exists_form_all
#print axioms RH.GravityLaw.RootIILimit.flow_form
#print axioms RH.GravityLaw.RootIILimit.act_form
