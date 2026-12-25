import Vendor.Whole.Dec25.RootIILimit.Statement
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.StateSymmetry

/-!
# On the lattices the evolution does move the states

`Statement.frozen_reference_fails` rules out a field whose evolution and reference state stand still when the overlap of the lowest state of the time `τ` with the evolved
one of the time `0` does not tend to modulus one along the lattices. Here: at every number of points `n + 1 ≥ 2` that overlap is less than one at some time, so
the lattice evolution is not trivial on the lowest states, whatever the renormalisation.

* `coup_ae`: the coupling as an operator is multiplication by `∑_i d(z_i, z_{i+1})²`, on every vector of the form domain.
* **`ground_moves`**: for two or more points no state is of lowest energy at two different couplings, because the coupling is not constant.
* **`lowest_not_followed`**: for the Gowdy couplings and two or more points there is a time `τ` with `|⟪Ω_τ, V τ 0 Ω_0⟫| < 1`, `Ω_τ` the lowest state of the time `τ`.

This is a statement at each number of points. That the overlaps stay away from one as `n → ∞` is not proved; it is the hypothesis of `frozen_reference_fails`.

Used by name: `ground_unique`, `muN_pos`, `rot_ne`, `coupC`, `norm_inner_eq_norm_iff`. New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

theorem ext_emb {N : ℕ} {a b : HN N} (h : ∀ v, ⟪embN N v, a⟫_ℂ = ⟪embN N v, b⟫_ℂ) : a = b := by
  obtain ⟨T⟩ := exists_waveSystem
  exact ext_inner_left ℂ fun y => congrFun ((formE T N).dense.equalizer (continuous_id.inner continuous_const)
    (continuous_id.inner continuous_const) (funext h)) y

/-- **The coupling operator is multiplication by the coupling.** -/
theorem coup_ae {N : ℕ} [NeZero N] {v : QN N} {c : HN N} (hc : ∀ u, ⟪u, coupOp N v⟫_ℂ = ⟪embN N u, c⟫_ℂ) :
    (c : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ((coupling z : ℝ) : ℂ) * embN N v z := by
  obtain ⟨C, hC⟩ := exists_coupC N
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.1 (dense_toQ (N := N) v)
  choose F hF using hw
  have hlim : Tendsto (fun n => toQ (F n)) atTop (𝓝 v) := hlim.congr fun n => (hF n).symm
  have e1 : C v = c := ext_emb fun u => by rw [← hC, hc]
  have e2 : ∀ F : Core N, C (toQ F) = coupC N F := fun F => ext_emb fun u => by rw [← hC, inner_coupC]
  have l1 : Tendsto (fun n => coupC N (F n)) atTop (𝓝 c) := by
    rw [← e1]; exact ((C.continuous.tendsto v).comp hlim).congr fun n => e2 (F n)
  have l2 : Tendsto (fun n => embN N (toQ (F n))) atTop (𝓝 (embN N v)) := ((embN N).continuous.tendsto v).comp hlim
  obtain ⟨φ, hφ, h1⟩ := (tendstoInMeasure_of_tendsto_Lp l1).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, h2⟩ := (tendstoInMeasure_of_tendsto_Lp (l2.comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  have h3 : ∀ᵐ z ∂muN N, ∀ n, coupC N (F n) z = ((coupling z : ℝ) : ℂ) * (F n).1 (cz z) := ae_all_iff.2 fun n => coupC_ae N (F n)
  have h4 : ∀ᵐ z ∂muN N, ∀ n, embN N (toQ (F n)) z = (F n).1 (cz z) := ae_all_iff.2 fun n => cv_ae none (F n)
  filter_upwards [h1, h2, h3, h4] with z a b k1 k2
  refine tendsto_nhds_unique (a.comp hψ.tendsto_atTop) ((b.const_mul ((coupling z : ℝ) : ℂ)).congr fun n => ?_)
  show _ * embN N (toQ (F (φ (ψ n)))) z = coupC N (F (φ (ψ n))) z
  rw [k1, k2]

variable {κ : Type*} (T : WaveSystem κ)

theorem continuous_coup (N : ℕ) : Continuous (coupling : (Fin N → ℍ) → ℝ) := continuous_finsetSum _ fun i _ => (continuous_gap i).pow 2

/-- For two or more points the coupling is not almost everywhere constant. -/
theorem coupling_not_const {N : ℕ} (hN : 2 ≤ N) (μ : ℝ) : ¬ ∀ᵐ z ∂muN N, coupling z = μ := fun h => by
  have key : ∀ z : Fin N → ℍ, (∀ k, z k ∈ tile) → coupling z = μ := fun z hz => by
    by_contra hne
    have hO : IsOpen {z : Fin N → ℍ | coupling z ≠ μ} := isOpen_ne_fun (continuous_coup N) continuous_const
    exact (muN_pos hO hne hz).ne' h
  have : NeZero N := ⟨by omega⟩
  set zB : ℍ := ptH (3 / 10) (show (0 : ℝ) < 11 by norm_num) with hB
  have hBm : zB ∈ tile := mem_tile_of (by rw [hB, ptH_re]; norm_num) (by rw [hB, ptH_re]; norm_num) (by rw [hB, ptH_im]; norm_num)
  have hAB : zB ≠ zA := fun h => by
    have := congrArg UpperHalfPlane.im h
    rw [hB, ptH_im, zA_im] at this
    norm_num at this
  have h0 : coupling (fun _ : Fin N => zA) = 0 := by simp [coupling, gap]
  have h1 := key (fun _ => zA) fun _ => zA_mem
  have h2 := key (Function.update (fun _ => zA) 0 zB) fun k => by
    by_cases hk : k = 0
    · subst hk; rw [Function.update_self]; exact hBm
    · rw [Function.update_of_ne hk]; exact zA_mem
  rw [← h1, h0] at h2
  refine absurd h2 (ne_of_gt (Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨0, Finset.mem_univ _, ?_⟩))
  have h3 : 0 < dist zB zA := dist_pos.2 hAB
  simp only [gap, Function.update_self, Function.update_of_ne (rot_ne hN 0)]
  positivity

/-- **No state is of lowest energy at two couplings**, for two or more points. -/
theorem ground_moves {N : ℕ} [NeZero N] (hN : 2 ≤ N) {ε ε' : ℝ} (hε : 0 ≤ ε) (hne : ε ≠ ε') {x : HN N} (hx : IsGround T N ε x)
    (hx' : IsGround T N ε' x) : x = 0 := by
  by_contra h0
  obtain ⟨u, hu, h1⟩ := id hx
  obtain ⟨u', hu', h2⟩ := hx'
  obtain rfl : u = u' := embN_injective (hu.trans hu'.symm)
  obtain ⟨c, hc, -⟩ := coup_exists N u
  have h3 : ((ε - ε' : ℝ) : ℂ) • c = ((lamN T N 0 ε - lamN T N 0 ε' : ℝ) : ℂ) • x := ext_emb fun w => by
    have a := h1 w
    have b := h2 w
    rw [inner_pert, hc] at a b
    rw [inner_smul_right, inner_smul_right]
    push_cast
    linear_combination a - b
  obtain ⟨w, -, -, -, hw, hall⟩ := ground_unique (N := N) T hε
  obtain ⟨a, ha⟩ := hall x hx
  have ha0 : a ≠ 0 := fun h => h0 (by rw [ha, h, zero_smul])
  refine coupling_not_const hN ((lamN T N 0 ε - lamN T N 0 ε') / (ε - ε')) ?_
  have hd : ε - ε' ≠ 0 := sub_ne_zero.2 hne
  have k1 := Lp.coeFn_smul ((ε - ε' : ℝ) : ℂ) c
  have k2 := Lp.coeFn_smul ((lamN T N 0 ε - lamN T N 0 ε' : ℝ) : ℂ) x
  have k3 : (x : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => a * w z := by rw [ha]; exact Lp.coeFn_smul a w
  rw [h3] at k1
  filter_upwards [k1, k2, k3, hw, coup_ae hc] with z a1 a2 a3 a4 a5
  have hxz : x z ≠ 0 := by rw [a3]; exact mul_ne_zero ha0 a4
  rw [a2, Pi.smul_apply, Pi.smul_apply, a5, hu, smul_eq_mul, smul_eq_mul, ← mul_assoc] at a1
  have a6 := mul_right_cancel₀ hxz a1
  rw [eq_div_iff hd]
  have : ((lamN T N 0 ε - lamN T N 0 ε' : ℝ) : ℂ) = ((coupling z * (ε - ε') : ℝ) : ℂ) := by rw [a6]; push_cast; ring
  exact (Complex.ofReal_injective this).symm

/-- **The evolution does not follow the lowest state**, for two or more points and the couplings of the Gowdy metric. -/
theorem lowest_not_followed {L : ℝ} {Z : ℝ → ℕ → ℝ} {ħ : ℝ} {n : ℕ} (h2 : 1 ≤ n) (hn : 0 < ħ * Z ħ n)
    {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V) :
    ∃ τ : ℝ, ‖⟪vac T (n + 1) (eps_nonneg (gRen Z ħ) n τ), V τ 0 (vac T (n + 1) (eps_nonneg (gRen Z ħ) n 0))⟫_ℂ‖ < 1 := by
  by_contra hcon
  push Not at hcon
  set x := vac T (n + 1) (eps_nonneg (gRen Z ħ) n 0) with hx
  have nx : ‖x‖ = 1 := norm_vac _ _ _
  -- the evolved state is of lowest energy at every time
  have hg : ∀ τ, IsGround T (n + 1) (eps (gRen Z ħ) n τ) (V τ 0 x) := fun τ => by
    set y := vac T (n + 1) (eps_nonneg (gRen Z ħ) n τ) with hy
    have ny : ‖y‖ = 1 := norm_vac _ _ _
    have k1 : ‖⟪y, V τ 0 x⟫_ℂ‖ = ‖y‖ * ‖V τ 0 x‖ := le_antisymm (norm_inner_le_norm _ _) (by
      rw [LinearIsometryEquiv.norm_map, nx, ny, one_mul]; exact hcon τ)
    have y0 : y ≠ 0 := fun h => by rw [h, norm_zero] at ny; exact zero_ne_one ny
    have x0 : V τ 0 x ≠ 0 := fun h => by
      have := LinearIsometryEquiv.norm_map (V τ 0) x
      rw [h, norm_zero, nx] at this
      exact zero_ne_one this
    obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff y0 x0).1 k1
    rw [hr]
    exact (isGround_vac T (n + 1) (eps_nonneg (gRen Z ħ) n τ)).smul (T := T) r
  -- so it does not move
  have hconst : ∀ τ, V τ 0 x = x := fun τ => by
    have hd : Dense ((ham T (n + 1) le_rfl).domain : Set (HN (n + 1))) := dense_range_res (formE T (n + 1)) (one_le_formM (n + 1) le_rfl)
    have h3 : ∀ f : (ham T (n + 1) le_rfl).domain, ⟪(f : HN (n + 1)), V τ 0 x⟫_ℂ = ⟪(f : HN (n + 1)), x⟫_ℂ := fun f => by
      have hder : ∀ t, HasDerivAt (fun t => ⟪(f : HN (n + 1)), V t 0 x⟫_ℂ) 0 t := fun t => by
        obtain ⟨h, h4⟩ := hV.schrodinger 0 x f t
        obtain ⟨h5, h6⟩ := (isGround_iff_ham T (n + 1) (eps_nonneg (gRen Z ħ) n t) _).1 (hg t)
        have h7 : ⟪ham T (n + 1) (eps_nonneg (gRen Z ħ) n t) ⟨f, h⟩, V t 0 x⟫_ℂ =
            ⟪(f : HN (n + 1)), ham T (n + 1) (eps_nonneg (gRen Z ħ) n t) ⟨V t 0 x, h5⟩⟫_ℂ :=
          op_formalAdjoint _ _ ⟨(f : HN (n + 1)), h⟩ ⟨V t 0 x, h5⟩
        refine h4.congr_deriv ?_
        rw [h7, h6, inner_smul_right, sub_self, mul_zero, mul_zero]
      have h8 := is_const_of_deriv_eq_zero (fun t => (hder t).differentiableAt) (fun t => (hder t).deriv) τ 0
      beta_reduce at h8
      rw [h8, hV.refl]
      rfl
    exact ext_inner_left ℂ fun y => congrFun (hd.denseRange_val.equalizer (g := fun y => ⟪y, V τ 0 x⟫_ℂ) (h := fun y => ⟪y, x⟫_ℂ)
      (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) (funext h3)) y
  have h4 := hg 1
  rw [hconst] at h4
  have hne : eps (gRen Z ħ) n 0 ≠ eps (gRen Z ħ) n 1 := by
    rw [gRen_eps n hn.le, gRen_eps n hn.le]
    refine fun h => ?_
    rw [div_left_inj' (by positivity)] at h
    have := Real.exp_injective h
    norm_num at this
  have h5 := ground_moves T (by omega) (eps_nonneg (gRen Z ħ) n 0) hne (isGround_vac T (n + 1) (eps_nonneg (gRen Z ħ) n 0)) h4
  rw [← hx] at h5
  rw [h5, norm_zero] at nx
  exact zero_ne_one nx

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.coup_ae
#print axioms RH.GravityLaw.RootIILimit.ground_moves
#print axioms RH.GravityLaw.RootIILimit.lowest_not_followed
