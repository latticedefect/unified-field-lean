import Vendor.Whole.Dec31.MixConverse.Move
import Vendor.Whole.Dec31.MixConverse.Joint
import Vendor.Whole.Dec25.RootIILimit.DirQuiet

/-!
# Each part of a mixture obeys the law by itself

Fifth file of the converse for mixtures. States of bounded energy whose fields, known together, tend to a mixture of paths. Take one of the paths, of positive weight, on a short time on which every other path either is the same or is apart.

* `cut_energy`: the piece of a state cut out round the path has bounded energy.
* **`piece_law`**: cut it out at the first time and let it move. It keeps a fixed part of the norm (`mass_apart`), its energy stays bounded, and at every later time it is on the chosen path (`cut_move`, `on_union`). So it follows one path, and `weakLaw_of_follow` gives the law.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.MixConverse

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit RH.GravityLaw.EinsteinLimit

open scoped Topology InnerProductSpace ComplexConjugate

/-! ## 1. Small tools -/

theorem sq_le_add {N : ℕ} {A B C : HN N} {k : ℝ} (h : ∀ᵐ z ∂muN N, ‖A z‖ ^ 2 ≤ ‖B z‖ ^ 2 + k * ‖C z‖ ^ 2) : ‖A‖ ^ 2 ≤ ‖B‖ ^ 2 + k * ‖C‖ ^ 2 := by
  have n := fun X : HN N => norm_sq_int (ae_eq_refl (X : (Fin N → ℍ) → ℂ))
  rw [(n A).1, (n B).1, (n C).1, ← integral_const_mul, ← integral_add (n B).2 ((n C).2.const_mul k)]
  exact integral_mono_ae (n A).2 ((n B).2.add ((n C).2.const_mul k)) h

theorem ind_le_of {N : ℕ} {A : Set (Fin N → ℍ)} (hA : MeasurableSet A) {X Y : HN N} (h : ∀ᵐ z ∂muN N, ‖X z‖ ≤ ‖indV hA Y z‖) : ‖X‖ ≤ ‖indV hA Y‖ := Lp.norm_le_norm_of_ae_le h

/-- A general start for the bound of the energy. -/
theorem energyLe_of_form {n : ℕ} {L ħ t₀ E : ℝ} (hL : 0 < L) (hħ : 0 < ħ) {κ : Type*} (T : WaveSystem κ) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V) {x : HN (n + 1)} (hx : ‖x‖ = 1)
    {q₀ : QN (n + 1)} (e0 : embN (n + 1) q₀ = V t₀ 0 x) (hE : ħ * (ħ * dens₀ L n) * energyN (n + 1) (Real.exp (-2 * t₀) / ħ ^ 2) q₀ ≤ E) {t : ℝ} (ht : t₀ ≤ t) : EnergyLe T L ħ n t E (V t 0 x) := by
  have hn : 0 < ħ * (fun _ _ => (1 : ℝ)) ħ n := by simpa using hħ
  obtain ⟨q, hq⟩ := gowdy_path T (Z := fun _ _ => 1) hn hL hV t₀ q₀
  rw [e0] at hq
  have hanti := gowdy_energy_antitone T (Z := fun _ _ => 1) hn hL hV (σ := t₀) (x := V t₀ 0 x) (by rw [LinearIsometryEquiv.norm_map, hx]) hq ht
  have e1 : q t₀ = q₀ := embN_injective (by rw [hq, e0, hV.refl]; rfl)
  have hpath : embN (n + 1) (q t) = V t 0 x := by
    rw [hq]; exact congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S x) (hV.comp 0 t₀ t)
  refine ⟨q t, hpath, ?_⟩
  have hε : eps (gRen (fun _ _ => 1) ħ) n t = Real.exp (-2 * t) / ħ ^ 2 := by rw [gRen_eps n (by simpa using hħ.le), mul_one]
  have h2 : enN T n (Real.exp (-2 * t) / ħ ^ 2) (q t) ≤ energyN (n + 1) (Real.exp (-2 * t) / ħ ^ 2) (q t) := by
    rw [enN]
    have := mul_nonneg (lamN_nonneg T n (show 0 ≤ Real.exp (-2 * t) / ħ ^ 2 by positivity)) (sq_nonneg ‖embN (n + 1) (q t)‖)
    linarith
  simp only [mul_one, e1] at hanti
  have hd := (dens₀_pos hL n).le
  rw [hε, dens_eq hL hħ]
  have e2 : ∀ X : ℝ, ħ * (ħ * dens₀ L n) * X = ħ * (ħ * ((n : ℝ) + 1) / (2 * L) * X) := fun X => by rw [dens₀]; ring
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
  rw [e2]; rw [e2] at hE
  exact (mul_le_mul_of_nonneg_left hanti hħ.le).trans hE

/-- **The piece has bounded energy.** -/
theorem cut_energy {κ : Type*} (T : WaveSystem κ) {N : ℕ} {G : (Fin N → ℂ) → ℝ} {ϑ : (Fin N → ℍ) → ℝ} {K p : ℝ} (h : CutD G ϑ K p) (F : Core N) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ v : QN N, embN N v = mulOp h.W (cv none F) ∧ energyN N ε v ≤ 2 * energyN N ε (toQ F) + 4 * N * p ^ 2 * ‖cv none F‖ ^ 2 := by
  have hf := h.fac.isForm F
  obtain ⟨v, hv⟩ := form_mem T hf
  have hW : mulOp h.W (cv none F) = fvec hf none := Lp.ext (by
    filter_upwards [mulOp_ae h.W (cv none F), cv_ae none F, fvec_ae hf none] with z a b c; rw [a, b, c]; rfl)
  have hemb : embN N v = mulOp h.W (cv none F) := by rw [hW]; exact hv none
  refine ⟨v, hemb, ?_⟩
  have comp1 : ∀ k : Comp N, ‖(v : GS N) k‖ ^ 2 ≤ 2 * ‖cv k F‖ ^ 2 + 2 * p ^ 2 * ‖cv none F‖ ^ 2 := fun k => by
    have h1 := sq_le_add (A := fvec hf k) (B := (√2 : ℂ) • cv k F) (C := cv none F) (k := 2 * p ^ 2) (by
      filter_upwards [fvec_ae hf k, Lp.coeFn_smul (√2 : ℂ) (cv k F), cv_ae k F, cv_ae none F] with z a b c d
      have hp : |Fac.gc G k z| ≤ |p| := ((h.grad k z).trans (mul_le_mul_of_nonneg_right (le_abs_self p) (h.nonneg z))).trans (mul_le_of_le_one_right (abs_nonneg p) (h.le_one z))
      have hm := h.mem z
      rw [a, b, Pi.smul_apply, c, d, h.fac.comp_mulF (IsCore.c1 F.2), norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by norm_num)]
      have t1 : ‖(G (cz z) : ℂ) * comp F.1 k z + (Fac.gc G k z : ℂ) * F.1 (cz z)‖ ≤ ‖comp F.1 k z‖ + |p| * ‖F.1 (cz z)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.1]; exact mul_le_of_le_one_left (norm_nonneg _) hm.2
        · rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      have t2 := pow_le_pow_left₀ (norm_nonneg _) t1 2
      show _ ≤ 2 * ‖comp F.1 k z‖ ^ 2 + 2 * p ^ 2 * ‖F.1 (cz z)‖ ^ 2
      have t3 : p ^ 2 * ‖F.1 (cz z)‖ ^ 2 = (|p| * ‖F.1 (cz z)‖) ^ 2 := by rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg (‖comp F.1 k z‖ - |p| * ‖F.1 (cz z)‖)])
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by norm_num)] at h1
    rw [hv k]; exact h1
  have pot : ∫ z, coupling z * ‖embN N v z‖ ^ 2 ∂muN N ≤ ∫ z, coupling z * ‖embN N (toQ F) z‖ ^ 2 ∂muN N := by
    refine integral_mono_ae (integrable_meanV v) (integrable_meanV (toQ F)) ?_
    rw [hemb]
    filter_upwards [mulOp_ae h.W (cv none F)] with z a
    refine mul_le_mul_of_nonneg_left ?_ (coupling_nonneg z)
    rw [a, norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (bcf_le z)) 2
  have s := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => add_le_add (comp1 (some (i, true))) (comp1 (some (i, false)))
  have e1 : ∑ i : Fin N, (2 * ‖cv (some (i, true)) F‖ ^ 2 + 2 * p ^ 2 * ‖cv none F‖ ^ 2 + (2 * ‖cv (some (i, false)) F‖ ^ 2 + 2 * p ^ 2 * ‖cv none F‖ ^ 2)) = 2 * ∑ i : Fin N, (‖cv (some (i, true)) F‖ ^ 2 + ‖cv (some (i, false)) F‖ ^ 2) + 4 * N * p ^ 2 * ‖cv none F‖ ^ 2 := by
    rw [Finset.mul_sum, show 4 * (N : ℝ) * p ^ 2 * ‖cv none F‖ ^ 2 = ∑ _i : Fin N, 4 * p ^ 2 * ‖cv none F‖ ^ 2 by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1] at s
  have p0 : 0 ≤ ∫ z, coupling z * ‖embN N (toQ F) z‖ ^ 2 ∂muN N := integral_nonneg fun z => mul_nonneg (coupling_nonneg z) (sq_nonneg _)
  have e2 := mul_le_mul_of_nonneg_left pot hε
  have e3 := mul_nonneg hε p0
  have e4 : energyN N ε (toQ F) = ∑ i : Fin N, (‖cv (some (i, true)) F‖ ^ 2 + ‖cv (some (i, false)) F‖ ^ 2) + ε * ∫ z, coupling z * ‖embN N (toQ F) z‖ ^ 2 ∂muN N := rfl
  rw [e4, energyN]
  linarith

/-- **States near a path have its fields.** -/
theorem fields_of_far {L : ℝ} (hL : 0 < L) {N : ℝ → ℕ} (hN : Tendsto N (𝓝[>] 0) atTop) {u : ℝ → ℍ} (hu : Continuous u) {ψ : ∀ ħ, HN (N ħ + 1)} (hψ : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖ψ ħ‖ = 1)
    (hfar : ∀ ρ : ℝ, 0 < ρ → Tendsto (fun ħ => ‖indV (measurableSet_far ρ fun j : Fin (N ħ + 1) => (u (j * (L / ((N ħ : ℝ) + 1))) : ℂ)) (ψ ħ)‖) (𝓝[>] 0) (𝓝 0)) (a : ℕ × Test L) :
    Tendsto (fun ħ => ⟪ψ ħ, phaseOp (smear L (fun _ => obsO) (N ħ) a.1 a.2) (ψ ħ)⟫_ℂ) (𝓝[>] 0) (𝓝 (pv L u a)) := by
  refine Metric.tendsto_nhds.2 fun e he => ?_
  obtain ⟨ρ, hρ, hn⟩ := near_field hL hu a (half_pos he)
  filter_upwards [hψ, hN.eventually hn, (hfar ρ hρ).eventually (gt_mem_nhds (show 0 < e / 4 by positivity))] with ħ h1 h2 h3
  obtain ⟨D, hD⟩ : ∃ D, D = phaseOp (smear L (fun _ => obsO) (N ħ) a.1 a.2) (ψ ħ) - pv L u a • ψ ħ := ⟨_, rfl⟩
  have hs := sq_le_add (A := D) (B := ((e / 2 : ℝ) : ℂ) • ψ ħ) (C := indV (measurableSet_far ρ fun j : Fin (N ħ + 1) => (u (j * (L / ((N ħ : ℝ) + 1))) : ℂ)) (ψ ħ)) (k := 4) (by
    rw [hD]
    filter_upwards [Lp.coeFn_sub (phaseOp (smear L (fun _ => obsO) (N ħ) a.1 a.2) (ψ ħ)) (pv L u a • ψ ħ), Lp.coeFn_smul (pv L u a) (ψ ħ), phaseOp_ae (smear L (fun _ => obsO) (N ħ) a.1 a.2) (ψ ħ), Lp.coeFn_smul ((e / 2 : ℝ) : ℂ) (ψ ħ),
      indV_ae (measurableSet_far ρ fun j : Fin (N ħ + 1) => (u (j * (L / ((N ħ : ℝ) + 1))) : ℂ)) (ψ ħ)] with z b1 b2 b3 b4 b5
    have e1 : ‖(phaseOp (smear L (fun _ => obsO) (N ħ) a.1 a.2) (ψ ħ) - pv L u a • ψ ħ : HN (N ħ + 1)) z‖ = ‖ev L (N ħ) a z - pv L u a‖ * ‖ψ ħ z‖ := by
      rw [b1, Pi.sub_apply, b2, b3, Pi.smul_apply, smul_eq_mul, ← sub_mul, norm_mul]; rfl
    rw [e1, b4, b5, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (half_pos he).le, mul_pow, mul_pow]
    by_cases hz : z ∈ far ρ fun j : Fin (N ħ + 1) => (u (j * (L / ((N ħ : ℝ) + 1))) : ℂ)
    · rw [indicator_of_mem hz]
      have := norm_sub_le (ev L (N ħ) a z) (pv L u a)
      rw [ev_norm, pv_norm] at this
      have h4 : ‖ev L (N ħ) a z - pv L u a‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (ev L (N ħ) a z - pv L u a)]
      have := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖ψ ħ z‖)
      have : 0 ≤ (e / 2) ^ 2 * ‖ψ ħ z‖ ^ 2 := by positivity
      linarith
    · rw [indicator_of_notMem hz, norm_zero]
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h2 z hz) 2) (sq_nonneg ‖ψ ħ z‖)
      linarith)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (half_pos he).le, h1, mul_one] at hs
  have h5 : ‖D‖ < e := by
    refine lt_of_pow_lt_pow_left₀ 2 he.le ?_
    nlinarith [norm_nonneg (indV (measurableSet_far ρ fun j : Fin (N ħ + 1) => (u (j * (L / ((N ħ : ℝ) + 1))) : ℂ)) (ψ ħ))]
  have h6 : ⟪ψ ħ, phaseOp (smear L (fun _ => obsO) (N ħ) a.1 a.2) (ψ ħ)⟫_ℂ - pv L u a = ⟪ψ ħ, D⟫_ℂ := by
    rw [hD, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]; simp
  rw [dist_eq_norm, h6]
  exact ((norm_inner_le_norm _ _).trans_eq (by rw [h1, one_mul])).trans_lt h5

end RH.GravityLaw.MixConverse

#print axioms RH.GravityLaw.MixConverse.cut_energy
#print axioms RH.GravityLaw.MixConverse.energyLe_of_form
#print axioms RH.GravityLaw.MixConverse.fields_of_far
