import Vendor.Whole.Jan01.UnfoldedMomentum.Space
import Vendor.Whole.Dec31.UnfoldedOnly.Step

/-!
# The lower bound of the energy and the momentum together, across walls

Seventh file. States of bounded energy follow a universe `u` of class `C²`, whatever walls it crosses. For numbers `λ(t), μ(t)`:

**`lower`**: `liminf ∫ (λ² · kinetic + μ² · bonds + λμ · momentum) dt ≥ ∫∮ (η − η²/2) |λ u_t + μ u_θ|²`, for every cut-off `η` off the walls.

The square of `lower_at` is integrated over the time. The currents of the gradients are then the change of the means of the observables (`ps_law`), and every term is a mean (`AtTime.mean`, `AtTime.steps`). The coefficients of `exists_coef` make the limit the classical one.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.EinsteinLimit (dens₀ obsO site_mem CutF pair)

open scoped Topology InnerProductSpace ComplexConjugate ContDiff Interval

/-- **States of bounded energy that follow a universe** on the open interval of times, as vectors of the form domain. -/
structure Fl (L τ₀ τ₁ : ℝ) (hL : 0 < L) (u : ℝ × ℝ → ℍ) (n : ℝ → ℕ) (q : ∀ ħ, ℝ → QU (n ħ) 1) (E : ℝ) : Prop where
  smooth : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 (fun r => (u r : ℂ)) r
  per : ∀ t θ, u (t, θ + L) = u (t, θ)
  many : Tendsto n (𝓝[>] 0) atTop
  sol : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ hħ : 0 < ħ, (sysU hL hħ (n ħ)).SolOn (q ħ) τ₀ τ₁
  unit : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo τ₀ τ₁, ‖embU (n ħ) 1 (q ħ t)‖ = 1
  energy : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo τ₀ τ₁, kap L ħ (n ħ) * en (epl ħ t) (q ħ t) ≤ E
  fields : ∀ t ∈ Ioo τ₀ τ₁, ∀ (v : ℕ) (h : Test L), Tendsto (fun ħ => ⟪embU (n ħ) 1 (q ħ t), UnfoldedLattice.phaseU (smear L (fun _ => obsO) (n ħ) v h) (embU (n ħ) 1 (q ħ t))⟫_ℂ) (𝓝[>] 0)
    (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (u (t, θ)) : ℝ) : ℂ) * Complex.I)))

/-- The kinetic energy, the energy of the bonds without the factor of the time, and the momentum, in the units of the classical lattice. -/
def kinU (L ħ : ℝ) {n : ℕ} (u : QU n 1) : ℝ := kap L ħ n * ∑ i, ∑ b, ‖gradU i b u‖ ^ 2

def bndU (L : ℝ) {n : ℕ} (u : QU n 1) : ℝ := dens₀ L n * ∑ i, ‖gapC n i u‖ ^ 2

def momL (L ħ : ℝ) {n : ℕ} (u : QU n 1) : ℝ := ħ * (((n : ℝ) + 1) / L) * momU u

variable {L τ₀ τ₁ : ℝ} {hL : 0 < L} {u : ℝ × ℝ → ℍ} {n : ℝ → ℕ} {q : ∀ ħ, ℝ → QU (n ħ) 1} {E : ℝ}

theorem en_split {ħ : ℝ} (hħ : 0 < ħ) {n : ℕ} (t : ℝ) (v : QU n 1) : kap L ħ n * en (epl ħ t) v = kinU L ħ v + Real.exp (-2 * t) * bndU L v := by
  rw [en, mul_add, kinU, bndU, ← mul_assoc, kap_epl hħ]; ring

theorem kinU_nonneg (hL : 0 < L) (ħ : ℝ) {n : ℕ} (v : QU n 1) : 0 ≤ kinU L ħ v := by
  have := (dens_pos hL n).le
  exact mul_nonneg (by unfold kap; positivity) (grad_nonneg v)

theorem bndU_nonneg (hL : 0 < L) {n : ℕ} (v : QU n 1) : 0 ≤ bndU L v := mul_nonneg (dens_pos hL n).le (Finset.sum_nonneg fun _ _ => by positivity)

/-- The bonds of the states are bounded, in the form used at one time. -/
theorem Fl.bonds (H : Fl L τ₀ τ₁ hL u n q E) (t₁ : ℝ) : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo τ₀ τ₁, t ≤ t₁ → ((n ħ : ℝ) + 1) * ∑ i, ‖gapC (n ħ) i (q ħ t)‖ ^ 2 ≤ 2 * L * (Real.exp (2 * t₁) * E) := by
  filter_upwards [H.sol, H.energy] with ħ ⟨hħ, _⟩ hE t ht ht1
  have h1 := hE t ht
  rw [en_split hħ] at h1
  have h2 := kinU_nonneg hL ħ (q ħ t)
  have h3 := bndU_nonneg hL (q ħ t)
  have h4 : bndU L (q ħ t) ≤ Real.exp (2 * t) * E := by
    have : Real.exp (2 * t) * (Real.exp (-2 * t) * bndU L (q ħ t)) = bndU L (q ħ t) := by rw [← mul_assoc, ← Real.exp_add]; simp
    rw [← this]; exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hE0 : 0 ≤ E := by nlinarith [Real.exp_pos (-2 * t), mul_nonneg (Real.exp_pos (-2 * t)).le h3]
  have h5 : Real.exp (2 * t) * E ≤ Real.exp (2 * t₁) * E := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hE0
  have h6 : ((n ħ : ℝ) + 1) * ∑ i, ‖gapC (n ħ) i (q ħ t)‖ ^ 2 = 2 * L * bndU L (q ħ t) := by rw [bndU, dens₀]; field_simp
  rw [h6]; exact mul_le_mul_of_nonneg_left (h4.trans h5) (by positivity)

theorem Fl.atTime (H : Fl L τ₀ τ₁ hL u n q E) {t : ℝ} (ht : t ∈ Ioo τ₀ τ₁) : AtTime L (fun θ => u (t, θ)) n (fun ħ => q ħ t) (2 * L * (Real.exp (2 * t) * E)) where
  cont := continuous_iff_continuousAt.2 fun θ => (cont_u (r := (t, θ)) H.smooth ht).comp (f := fun θ : ℝ => (t, θ)) (by fun_prop)
  many := H.many
  unit := H.unit.mono fun _ h => h t ht
  bonds := (H.bonds t).mono fun _ h => h t ht le_rfl
  fields := H.fields t ht

theorem continuous_mn (f : ℂ → ℝ) {K : Set ℍ} (hf : SiteF f K) {n : ℕ} (i : Fin (n + 1)) : Continuous fun v : QU n 1 => mn f i (embU n 1 v) := by
  obtain ⟨B, B', _, _, h⟩ := exists_site hf
  obtain ⟨h, -⟩ := h n i
  exact (continuous_ps h).congr fun v => ps_site h v

/-- The quadratic form of the square is continuous on the form domain, and of quadratic growth. -/
theorem quad_growth (hL : 0 < L) (ħ : ℝ) (n : ℕ) : ∃ C : ℝ, ∀ v : QU n 1, |kinU L ħ v| ≤ C * ‖v‖ ^ 2 ∧ |bndU L v| ≤ C * ‖v‖ ^ 2 ∧ |momL L ħ v| ≤ C * ‖v‖ ^ 2 := by
  have hd := (dens_pos hL n).le
  have hk : 0 ≤ kap L ħ n := by unfold kap; positivity
  have h1 : ∀ v : QU n 1, ∑ i, ∑ b, ‖gradU i b v‖ ^ 2 ≤ ‖v‖ ^ 2 ∧ ∑ i, ‖gapC n i v‖ ^ 2 ≤ ‖v‖ ^ 2 := fun v => by
    rw [norm_parts]
    have a := grad_nonneg v
    have b : 0 ≤ ∑ i, ‖gapC n i v‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    have c := sq_nonneg ‖embU n 1 v‖
    constructor <;> linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |ħ * (((n : ℝ) + 1) / L)| * (((n : ℝ) + 1) * 2) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  refine ⟨kap L ħ n + dens₀ L n + M, fun v => ?_⟩
  have p := sq_nonneg ‖v‖
  have q1 := mul_nonneg hk p
  have q2 := mul_nonneg hd p
  have q3 := mul_nonneg hM0 p
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg (kinU_nonneg hL ħ v), kinU]
    have := mul_le_mul_of_nonneg_left (h1 v).1 hk
    nlinarith
  · rw [abs_of_nonneg (bndU_nonneg hL v), bndU]
    have := mul_le_mul_of_nonneg_left (h1 v).2 hd
    nlinarith
  · have h2 : |momU v| ≤ (((n : ℝ) + 1) * 2) * ‖v‖ ^ 2 := by
      have h3 : ∀ i : Fin (n + 1), ∀ b : Bool, |(⟪stepU i b v, gradU i b v⟫_ℂ).im| ≤ ‖v‖ ^ 2 := fun i b => by
        have s1 : ‖stepU i b v‖ ≤ ‖v‖ := by
          refine le_of_sq_le_sq ?_ (norm_nonneg _)
          have a := Finset.single_le_sum (f := fun b => ‖stepU i b v‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)
          have c := Finset.single_le_sum (f := fun i => ‖gapC n i v‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
          simp only [sum_stepU] at a
          exact a.trans (c.trans (h1 v).2)
        refine (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
        rw [pow_two]; exact mul_le_mul s1 (gradU_le i b v) (norm_nonneg _) (norm_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => h3 i b)).trans (le_of_eq ?_))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    rw [momL, abs_mul]
    have := mul_le_mul_of_nonneg_left h2 (abs_nonneg (ħ * (((n : ℝ) + 1) / L)))
    rw [← mul_assoc, ← hM] at this
    linarith

theorem continuous_kinU (ħ : ℝ) (n : ℕ) : Continuous fun v : QU n 1 => kinU L ħ v := by
  unfold kinU
  exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun b _ => ((gradU i b).continuous.norm).pow 2)

theorem continuous_bndU (n : ℕ) : Continuous fun v : QU n 1 => bndU L v := by
  unfold bndU
  exact continuous_const.mul (continuous_finsetSum _ fun i _ => ((gapC n i).continuous.norm).pow 2)

/-- **The square's left side is integrable over the time.** -/
theorem Fl.intT (H : Fl L τ₀ τ₁ hL u n q E) {s t : ℝ} (hs : τ₀ < s) (hst : s ≤ t) (ht : t < τ₁) : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ a b c : ℝ → ℝ, Continuous a → Continuous b → Continuous c →
    IntervalIntegrable (fun r => a r * kinU L ħ (q ħ r) + b r * bndU L (q ħ r) + c r * momL L ħ (q ħ r)) volume s t := by
  filter_upwards [H.sol] with ħ ⟨hħ, hq⟩ a b c ca cb cc
  obtain ⟨C, hC⟩ := quad_growth hL ħ (n ħ)
  have one : ∀ (w : ℝ → ℝ), Continuous w → ∀ (Φ : QU (n ħ) 1 → ℝ), Continuous Φ → (∀ v, |Φ v| ≤ C * ‖v‖ ^ 2) → IntervalIntegrable (fun r => w r * Φ (q ħ r)) volume s t := fun w cw Φ cΦ bΦ => by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := s) (b := t)).exists_bound_of_continuousOn cw.continuousOn
    refine (lim_int hL hħ hq hs hst ht (Ψ := fun p => w p.1 * Φ p.2) ((cw.comp continuous_fst).mul (cΦ.comp continuous_snd)) (C := |M| * C) fun r hr v => ?_).1
    show |w r * Φ v| ≤ _
    rw [abs_mul, mul_assoc]
    exact mul_le_mul ((hM r hr).trans (le_abs_self _)) (bΦ v) (abs_nonneg _) (abs_nonneg _)
  exact ((one a ca _ (continuous_kinU ħ _) fun v => (hC v).1).add (one b cb _ (continuous_bndU _) fun v => (hC v).2.1)).add (one c cc _ (continuous_const.mul continuous_momU) fun v => (hC v).2.2)

set_option maxHeartbeats 2000000 in
/-- **The lower bound**, for a cut-off `η` off the walls. -/
theorem lower (H : Fl L τ₀ τ₁ hL u n q E) {lam lam' μ : ℝ → ℝ} (hlam : ContDiff ℝ 1 lam) (hlam' : ∀ r, HasDerivAt lam (lam' r) r) (clam' : Continuous lam') (hμ : ContDiff ℝ 1 μ) {η χ : ℂ → ℝ} {U U' : Set ℂ} (hη : CutF η U') (hχ : CutF χ U) (hηU : ∀ z, η z ≠ 0 → z ∈ U)
    {s t : ℝ} (hs : τ₀ < s) (hst : s ≤ t) (ht : t < τ₁) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ ħ in 𝓝[>] (0 : ℝ),
      (∫ r in s..t, ∫ θ in (0 : ℝ)..L, (tq η (u (r, θ)) - 1 / 2 * tq η (u (r, θ)) ^ 2) * pair (u (r, θ)) (fderiv ℝ (fun r => (u r : ℂ)) (r, θ) (lam r, μ r)) (fderiv ℝ (fun r => (u r : ℂ)) (r, θ) (lam r, μ r))) - ε ≤
        ∫ r in s..t, (lam r ^ 2 * kinU L ħ (q ħ r) + μ r ^ 2 * bndU L (q ħ r) + lam r * μ r * momL L ħ (q ħ r)) := by
  have sχ := siteF_cutF hχ
  obtain ⟨K, hK⟩ : ∃ K : Set ℍ, K = {z : ℍ | (z : ℂ) ∈ tsupport χ} := ⟨_, rfl⟩
  rw [← hK] at sχ
  have sfk : ∀ k, SiteF (fk χ k) K := fun k => siteF_fk sχ k
  obtain ⟨c, ct, cx, hcc, pc, hcd, hcl⟩ := exists_coef (L := L) (ν := fun r => (lam r, μ r)) hη H.smooth hχ hηU (hlam.prodMk hμ) H.per hs hst ht
  have hI : ∀ r ∈ Icc s t, r ∈ Ioo τ₀ τ₁ := fun r hr => ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩
  obtain ⟨B, hB0, hB⟩ := fk_inv sχ
  have hk : ∀ (N : ℕ) (i : Fin (N + 1)) (k : Fin 3), Inv (tg i (siteU (N := N) (fk χ k) i)) B := fun N i k => hB N i k
  -- one bound for the coefficients
  obtain ⟨G, hG0, hG⟩ : ∃ G : ℝ, 0 ≤ G ∧ ∀ k, ∀ r ∈ Icc s t, ∀ θ ∈ Icc (-L) L, |c k (r, θ)| ≤ G ∧ |ct k (r, θ)| ≤ G ∧ |cx k (r, θ)| ≤ G := by
    have hcpt : IsCompact (Icc s t ×ˢ Icc (-L) L) := isCompact_Icc.prod isCompact_Icc
    have : ∀ k, ∃ G : ℝ, 0 ≤ G ∧ ∀ p ∈ Icc s t ×ˢ Icc (-L) L, |c k p| ≤ G ∧ |ct k p| ≤ G ∧ |cx k p| ≤ G := fun k => by
      obtain ⟨a, ha⟩ := hcpt.exists_bound_of_continuousOn (hcc k).1.continuousOn
      obtain ⟨b, hb⟩ := hcpt.exists_bound_of_continuousOn (hcc k).2.1.continuousOn
      obtain ⟨d, hd⟩ := hcpt.exists_bound_of_continuousOn (hcc k).2.2.continuousOn
      refine ⟨|a| + |b| + |d|, by positivity, fun p hp => ⟨?_, ?_, ?_⟩⟩
      · linarith [(Real.norm_eq_abs _).symm.trans_le (ha p hp), le_abs_self a, abs_nonneg b, abs_nonneg d]
      · linarith [(Real.norm_eq_abs _).symm.trans_le (hb p hp), le_abs_self b, abs_nonneg a, abs_nonneg d]
      · linarith [(Real.norm_eq_abs _).symm.trans_le (hd p hp), le_abs_self d, abs_nonneg b, abs_nonneg a]
    choose G hG0 hG using this
    refine ⟨∑ k, G k, Finset.sum_nonneg fun k _ => hG0 k, fun k r hr θ hθ => ?_⟩
    have h1 := Finset.single_le_sum (f := G) (fun k _ => hG0 k) (Finset.mem_univ k)
    obtain ⟨a, b, d⟩ := hG k (r, θ) ⟨hr, hθ⟩
    exact ⟨a.trans h1, b.trans h1, d.trans h1⟩
  have hsite : ∀ (N : ℕ) (i : Fin (N + 1)), (i : ℝ) * (L / ((N : ℝ) + 1)) ∈ Icc (-L) L := fun N i => ⟨by linarith [(site_mem hL i).1], (site_mem hL i).2⟩
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc s t, |lam r| ≤ M ∧ |lam' r| ≤ M ∧ |μ r| ≤ M := by
    obtain ⟨a, ha⟩ := (isCompact_Icc (a := s) (b := t)).exists_bound_of_continuousOn hlam.continuous.continuousOn
    obtain ⟨b, hb⟩ := (isCompact_Icc (a := s) (b := t)).exists_bound_of_continuousOn clam'.continuousOn
    obtain ⟨d, hd⟩ := (isCompact_Icc (a := s) (b := t)).exists_bound_of_continuousOn hμ.continuous.continuousOn
    refine ⟨|a| + |b| + |d|, by positivity, fun p hp => ⟨?_, ?_, ?_⟩⟩
    · linarith [(Real.norm_eq_abs _).symm.trans_le (ha p hp), le_abs_self a, abs_nonneg b, abs_nonneg d]
    · linarith [(Real.norm_eq_abs _).symm.trans_le (hb p hp), le_abs_self b, abs_nonneg a, abs_nonneg d]
    · linarith [(Real.norm_eq_abs _).symm.trans_le (hd p hp), le_abs_self d, abs_nonneg b, abs_nonneg a]
  -- the sums
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ → (Fin 3 → ℝ × ℝ → ℝ) → ℝ, A = fun ħ r d => L / ((n ħ : ℝ) + 1) * ∑ i : Fin (n ħ + 1), ∑ k, d k (r, i * (L / ((n ħ : ℝ) + 1))) * mn (fk χ k) i (embU (n ħ) 1 (q ħ r)) := ⟨_, rfl⟩
  obtain ⟨St, hSt⟩ : ∃ St : ℝ → ℝ → ℝ, St = fun ħ r => ∑ i : Fin (n ħ + 1), ∑ k, c k (r, i * (L / ((n ħ : ℝ) + 1))) * stq (hk (n ħ) i k) (q ħ r) := ⟨_, rfl⟩
  obtain ⟨Sq, hSq⟩ : ∃ Sq : ℝ → ℝ → ℝ, Sq = fun ħ r => L / ((n ħ : ℝ) + 1) * ∑ i : Fin (n ħ + 1), ∑ k, ∑ l, c k (r, i * (L / ((n ħ : ℝ) + 1))) * c l (r, i * (L / ((n ħ : ℝ) + 1))) * mn (gsq χ k l) i (embU (n ħ) 1 (q ħ r)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ → ℝ, R = fun ħ r => -(lam' r * A ħ r c + lam r * A ħ r ct) + μ r * St ħ r - 1 / 2 * Sq ħ r := ⟨_, rfl⟩
  -- their limits at one time
  have cline : ∀ {d : ℝ × ℝ → ℝ}, Continuous d → ∀ r, Continuous fun θ => d (r, θ) := fun hd r => hd.comp (by fun_prop)
  have tqc : ∀ {f : ℂ → ℝ}, SiteF f K → ∀ r ∈ Icc s t, Continuous fun θ => tq f (u (r, θ)) := fun hf r hr => (continuous_tq hf).comp (H.atTime (hI r hr)).cont
  have limA : ∀ r ∈ Icc s t, ∀ d : Fin 3 → ℝ × ℝ → ℝ, (∀ k, Continuous (d k)) → Tendsto (fun ħ => A ħ r d) (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..L, ∑ k, d k (r, θ) * tq (fk χ k) (u (r, θ)))) := fun r hr d hd => by
    have h1 := tendsto_finsetSum Finset.univ fun k (_ : k ∈ Finset.univ) => (H.atTime (hI r hr)).mean hL (sfk k) (cline (hd k) r)
    have e : ∫ θ in (0 : ℝ)..L, ∑ k, d k (r, θ) * tq (fk χ k) (u (r, θ)) = ∑ k, ∫ θ in (0 : ℝ)..L, d k (r, θ) * tq (fk χ k) (u (r, θ)) := intervalIntegral.integral_finsetSum fun k _ => ((cline (hd k) r).mul (tqc (sfk k) r hr)).intervalIntegrable _ _
    rw [e]
    refine h1.congr fun ħ => ?_
    rw [hA]; simp only
    rw [← Finset.mul_sum, Finset.sum_comm]
  have limSt : ∀ r ∈ Icc s t, Tendsto (fun ħ => St ħ r) (𝓝[>] 0) (𝓝 (-∫ θ in (0 : ℝ)..L, ∑ k, cx k (r, θ) * tq (fk χ k) (u (r, θ)))) := fun r hr => by
    have h1 := tendsto_finsetSum Finset.univ fun k (_ : k ∈ Finset.univ) => (H.atTime (hI r hr)).steps hL (sfk k) (fun ħ i => hk (n ħ) i k) (c := fun θ => c k (r, θ)) (fun θ => (hcd k r hr θ).2) (cline (hcc k).2.2 r) fun θ => pc k r θ
    have e : ∫ θ in (0 : ℝ)..L, ∑ k, cx k (r, θ) * tq (fk χ k) (u (r, θ)) = ∑ k, ∫ θ in (0 : ℝ)..L, cx k (r, θ) * tq (fk χ k) (u (r, θ)) := intervalIntegral.integral_finsetSum fun k _ => ((cline (hcc k).2.2 r).mul (tqc (sfk k) r hr)).intervalIntegrable _ _
    rw [e, ← Finset.sum_neg_distrib]
    refine h1.congr fun ħ => ?_
    rw [hSt]; simp only
    rw [Finset.sum_comm]
  have limSq : ∀ r ∈ Icc s t, Tendsto (fun ħ => Sq ħ r) (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..L, ∑ k, ∑ l, c k (r, θ) * c l (r, θ) * tq (gsq χ k l) (u (r, θ)))) := fun r hr => by
    have h1 := tendsto_finsetSum Finset.univ fun k (_ : k ∈ Finset.univ) => tendsto_finsetSum Finset.univ fun l (_ : l ∈ Finset.univ) =>
      (H.atTime (hI r hr)).mean hL (siteF_gsq sχ k l) ((cline (hcc k).1 r).mul (cline (hcc l).1 r))
    have ii : ∀ k l, IntervalIntegrable (fun θ => c k (r, θ) * c l (r, θ) * tq (gsq χ k l) (u (r, θ))) volume 0 L := fun k l => (((cline (hcc k).1 r).mul (cline (hcc l).1 r)).mul (tqc (siteF_gsq sχ k l) r hr)).intervalIntegrable _ _
    have e : ∫ θ in (0 : ℝ)..L, ∑ k, ∑ l, c k (r, θ) * c l (r, θ) * tq (gsq χ k l) (u (r, θ)) = ∑ k, ∑ l, ∫ θ in (0 : ℝ)..L, c k (r, θ) * c l (r, θ) * tq (gsq χ k l) (u (r, θ)) :=
      (intervalIntegral.integral_finsetSum fun k _ => (continuous_finsetSum _ fun l _ => ((cline (hcc k).1 r).mul (cline (hcc l).1 r)).mul (tqc (siteF_gsq sχ k l) r hr)).intervalIntegrable _ _).trans
        (Finset.sum_congr rfl fun k _ => intervalIntegral.integral_finsetSum fun l _ => ii k l)
    rw [e]
    refine h1.congr fun ħ => ?_
    rw [hSq]; simp only
    simp only [Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Finset.sum_comm
  -- the limit of the whole at one time
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℝ, J = fun r => ∫ θ in (0 : ℝ)..L, (tq η (u (r, θ)) - 1 / 2 * tq η (u (r, θ)) ^ 2) * pair (u (r, θ)) (fderiv ℝ (fun r => (u r : ℂ)) (r, θ) (lam r, μ r)) (fderiv ℝ (fun r => (u r : ℂ)) (r, θ) (lam r, μ r)) := ⟨_, rfl⟩
  have zeroA : ∀ r ∈ Icc s t, Tendsto (fun ħ => A ħ r c) (𝓝[>] 0) (𝓝 0) := fun r hr => by
    have h1 := limA r hr c fun k => (hcc k).1
    rwa [intervalIntegral.integral_congr (g := fun _ => 0) fun θ _ => (hcl r hr θ).1, intervalIntegral.integral_zero] at h1
  have limR : ∀ r ∈ Icc s t, Tendsto (fun ħ => R ħ r) (𝓝[>] 0) (𝓝 (J r)) := fun r hr => by
    have h1 := ((((zeroA r hr).const_mul (lam' r)).add ((limA r hr ct fun k => (hcc k).2.1).const_mul (lam r))).neg.add ((limSt r hr).const_mul (μ r))).sub ((limSq r hr).const_mul (1 / 2))
    have i1 : IntervalIntegrable (fun θ => ∑ k, ct k (r, θ) * tq (fk χ k) (u (r, θ))) volume 0 L := (continuous_finsetSum _ fun k _ => (cline (hcc k).2.1 r).mul (tqc (sfk k) r hr)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ => ∑ k, cx k (r, θ) * tq (fk χ k) (u (r, θ))) volume 0 L := (continuous_finsetSum _ fun k _ => (cline (hcc k).2.2 r).mul (tqc (sfk k) r hr)).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun θ => ∑ k, ∑ l, c k (r, θ) * c l (r, θ) * tq (gsq χ k l) (u (r, θ))) volume 0 L :=
      (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ => ((cline (hcc k).1 r).mul (cline (hcc l).1 r)).mul (tqc (siteF_gsq sχ k l) r hr)).intervalIntegrable _ _
    have e1 : J r = -(lam' r * 0 + lam r * ∫ θ in (0 : ℝ)..L, ∑ k, ct k (r, θ) * tq (fk χ k) (u (r, θ))) + μ r * -(∫ θ in (0 : ℝ)..L, ∑ k, cx k (r, θ) * tq (fk χ k) (u (r, θ))) - 1 / 2 * ∫ θ in (0 : ℝ)..L, ∑ k, ∑ l, c k (r, θ) * c l (r, θ) * tq (gsq χ k l) (u (r, θ)) := by
      have e2 : J r = ∫ θ in (0 : ℝ)..L, (-(lam r * ∑ k, ct k (r, θ) * tq (fk χ k) (u (r, θ)) + μ r * ∑ k, cx k (r, θ) * tq (fk χ k) (u (r, θ))) - 1 / 2 * ∑ k, ∑ l, c k (r, θ) * c l (r, θ) * tq (gsq χ k l) (u (r, θ))) := by
        rw [hJ]; exact intervalIntegral.integral_congr fun θ _ => ((hcl r hr θ).2).symm
      have j1 := i1.const_mul (lam r)
      have j2 := i2.const_mul (μ r)
      have j3 : IntervalIntegrable (fun θ => -(lam r * ∑ k, ct k (r, θ) * tq (fk χ k) (u (r, θ)) + μ r * ∑ k, cx k (r, θ) * tq (fk χ k) (u (r, θ)))) volume 0 L := (j1.add j2).neg
      rw [e2, intervalIntegral.integral_sub j3 (i3.const_mul _), intervalIntegral.integral_neg, intervalIntegral.integral_add j1 j2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [e1, hR]
    exact h1
  -- a bound that does not depend on Planck's constant
  have bf : ∀ k, ∃ b : ℝ, 0 ≤ b ∧ ∀ z : ℍ, |fk χ k z| ≤ b := fun k => (sfk k).exists_bound
  choose bb hbb0 hbb using bf
  have bg : ∀ k l, ∃ b : ℝ, 0 ≤ b ∧ ∀ z : ℍ, |gsq χ k l z| ≤ b := fun k l => (siteF_gsq sχ k l).exists_bound
  choose bd hbd0 hbd using bg
  have sb := fun k => steps_bound (sfk k) hL
  choose Cs hCs0 hCs using sb
  have hsI : s ∈ Icc s t := ⟨le_rfl, hst⟩
  have avg : ∀ (N : ℕ) (x : Fin (N + 1) → ℝ) (b : ℝ), (∀ i, |x i| ≤ b) → |L / ((N : ℝ) + 1) * ∑ i, x i| ≤ L * b := fun N x b hx => by
    rw [abs_mul, abs_of_pos (show 0 < L / ((N : ℝ) + 1) by positivity)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hx i)) (by positivity)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (M * (L * ∑ k, G * bb k) + M * (L * ∑ k, G * bb k)) + M * ∑ k, Cs k * G * (1 + 2 * L * (Real.exp (2 * t) * |E|)) + 1 / 2 * (L * ∑ k, ∑ l, G * G * bd k l) := ⟨_, rfl⟩
  have bdR : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ r ∈ Icc s t, |R ħ r| ≤ D := by
    filter_upwards [H.unit, H.bonds t, H.many.eventually_ge_atTop 1] with ħ hu hb hn r hr
    have hu := hu r (hI r hr)
    have bA : ∀ d : Fin 3 → ℝ × ℝ → ℝ, (∀ k, ∀ θ ∈ Icc (-L) L, |d k (r, θ)| ≤ G) → |A ħ r d| ≤ L * ∑ k, G * bb k := fun d hd => by
      rw [hA]
      refine avg _ _ _ fun i => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]; exact mul_le_mul (hd k _ (hsite _ i)) (abs_mn_le (sfk k) (hbb0 k) (hbb k) i hu) (abs_nonneg _) hG0
    have b1 := bA c fun k θ hθ => (hG k r hr θ hθ).1
    have b2 := bA ct fun k θ hθ => (hG k r hr θ hθ).2.1
    have b3 : |St ħ r| ≤ ∑ k, Cs k * G * (1 + 2 * L * (Real.exp (2 * t) * |E|)) := by
      have hgap : ∑ i, ‖gapC (n ħ) i (q ħ r)‖ ^ 2 ≤ 2 * L * (Real.exp (2 * t) * |E|) := by
        have h1 := hb r (hI r hr) hr.2
        have h0 : 0 ≤ ∑ i, ‖gapC (n ħ) i (q ħ r)‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
        have h2 : 2 * L * (Real.exp (2 * t) * E) ≤ 2 * L * (Real.exp (2 * t) * |E|) := by gcongr; exact le_abs_self E
        nlinarith [Nat.cast_nonneg (α := ℝ) (n ħ)]
      rw [hSt]; simp only
      rw [Finset.sum_comm]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      exact hCs k (n ħ) hn (fun i => hk (n ħ) i k) (q ħ r) hu (fun θ => (hcd k r hr θ).2) (fun θ => pc k r θ) (fun θ hθ => ⟨(hG k r hr θ hθ).1, (hG k r hr θ hθ).2.2⟩) hgap
    have b4 : |Sq ħ r| ≤ L * ∑ k, ∑ l, G * G * bd k l := by
      rw [hSq]
      refine avg _ _ _ fun i => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_))
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hG k r hr _ (hsite _ i)).1 (hG l r hr _ (hsite _ i)).1 (abs_nonneg _) hG0) (abs_mn_le (siteF_gsq sχ k l) (hbd0 k l) (hbd k l) i hu) (abs_nonneg _) (by positivity)
    obtain ⟨m1, m2, m3⟩ := hM r hr
    rw [hR, hD]; simp only
    have c1 : |lam' r * A ħ r c| ≤ M * (L * ∑ k, G * bb k) := by rw [abs_mul]; exact mul_le_mul m2 b1 (abs_nonneg _) hM0
    have c2 : |lam r * A ħ r ct| ≤ M * (L * ∑ k, G * bb k) := by rw [abs_mul]; exact mul_le_mul m1 b2 (abs_nonneg _) hM0
    have c3 : |μ r * St ħ r| ≤ M * ∑ k, Cs k * G * (1 + 2 * L * (Real.exp (2 * t) * |E|)) := by rw [abs_mul]; exact mul_le_mul m3 b3 (abs_nonneg _) hM0
    rw [abs_le] at c1 c2 c3 b4 ⊢
    constructor <;> linarith
  -- the sums along the solution are integrable over the time
  have intR : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), IntervalIntegrable (fun r => A ħ r c) volume s t ∧ IntervalIntegrable (fun r => lam' r * A ħ r c + lam r * A ħ r ct) volume s t ∧ IntervalIntegrable (fun r => μ r * St ħ r - 1 / 2 * Sq ħ r) volume s t ∧
      (∀ (i : Fin (n ħ + 1)) (k : Fin 3), IntervalIntegrable (fun r => lam r * c k (r, i * (L / ((n ħ : ℝ) + 1))) * gcur (hk (n ħ) i k) (q ħ r)) volume s t) ∧
      (∀ (i : Fin (n ħ + 1)) (k : Fin 3), IntervalIntegrable (fun r => (lam' r * c k (r, i * (L / ((n ħ : ℝ) + 1))) + lam r * ct k (r, i * (L / ((n ħ : ℝ) + 1)))) * mn (fk χ k) i (embU (n ħ) 1 (q ħ r))) volume s t) := by
    filter_upwards [H.sol] with ħ ⟨hħ, hq⟩
    have one : ∀ (w : ℝ → ℝ), Continuous w → ∀ (Φ : QU (n ħ) 1 → ℝ), Continuous Φ → (∃ C, ∀ v, |Φ v| ≤ C * ‖v‖ ^ 2) → IntervalIntegrable (fun r => w r * Φ (q ħ r)) volume s t := fun w cw Φ cΦ ⟨C, bΦ⟩ => by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := s) (b := t)).exists_bound_of_continuousOn cw.continuousOn
      refine (lim_int hL hħ hq hs hst ht (Ψ := fun p => w p.1 * Φ p.2) ((cw.comp continuous_fst).mul (cΦ.comp continuous_snd)) (C := |M| * C) fun r hr v => ?_).1
      show |w r * Φ v| ≤ _
      rw [abs_mul, mul_assoc]
      exact mul_le_mul ((hM r hr).trans (le_abs_self _)) (bΦ v) (abs_nonneg _) (abs_nonneg _)
    have cst : ∀ {d : ℝ × ℝ → ℝ}, Continuous d → ∀ θ, Continuous fun r => d (r, θ) := fun hd θ => hd.comp (by fun_prop)
    have mnI : ∀ {f : ℂ → ℝ} (_ : SiteF f K) (i : Fin (n ħ + 1)), Continuous (fun v : QU (n ħ) 1 => mn f i (embU (n ħ) 1 v)) ∧ ∃ C, ∀ v : QU (n ħ) 1, |mn f i (embU (n ħ) 1 v)| ≤ C * ‖v‖ ^ 2 := fun hf i => by
      obtain ⟨B, B', _, _, h⟩ := exists_site hf
      obtain ⟨h, -⟩ := h (n ħ) i
      exact ⟨continuous_mn _ hf i, B, fun v => by rw [← ps_site h]; exact abs_ps_le h v⟩
    have stI : ∀ (i : Fin (n ħ + 1)) (k : Fin 3), Continuous (fun v : QU (n ħ) 1 => stq (hk (n ħ) i k) v) ∧ ∃ C, ∀ v : QU (n ħ) 1, |stq (hk (n ħ) i k) v| ≤ C * ‖v‖ ^ 2 := fun i k => by
      refine ⟨?_, ∑ _b : Bool, B, fun v => ?_⟩
      · unfold stq
        exact continuous_finsetSum _ fun b _ => Complex.continuous_re.comp ((stepU i b).continuous.inner ((bmul _ B _).continuous.comp (embU (n ħ) 1).continuous))
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun b _ => (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
        have s1 : ‖stepU i b v‖ ≤ 1 * ‖v‖ := (stepU i b).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) v
        calc _ ≤ (1 * ‖v‖) * (B * ‖v‖) := mul_le_mul s1 ((norm_bmul_le _ _ _).trans (mul_le_mul_of_nonneg_left (emb_le v) hB0)) (norm_nonneg _) (by positivity)
          _ = _ := by ring
    have gI : ∀ (i : Fin (n ħ + 1)) (k : Fin 3), IntervalIntegrable (fun r => lam r * c k (r, i * (L / ((n ħ : ℝ) + 1))) * gcur (hk (n ħ) i k) (q ħ r)) volume s t := fun i k =>
      one (fun r => lam r * c k (r, i * (L / ((n ħ : ℝ) + 1)))) (hlam.continuous.mul (cst (hcc k).1 _)) _ (continuous_gcur _) ⟨_, fun v => abs_gcur_le _ v⟩
    have mI : ∀ (i : Fin (n ħ + 1)) (k : Fin 3), IntervalIntegrable (fun r => (lam' r * c k (r, i * (L / ((n ħ : ℝ) + 1))) + lam r * ct k (r, i * (L / ((n ħ : ℝ) + 1)))) * mn (fk χ k) i (embU (n ħ) 1 (q ħ r))) volume s t := fun i k =>
      one (fun r => lam' r * c k (r, i * (L / ((n ħ : ℝ) + 1))) + lam r * ct k (r, i * (L / ((n ħ : ℝ) + 1)))) ((clam'.mul (cst (hcc k).1 _)).add (hlam.continuous.mul (cst (hcc k).2.1 _))) _ (mnI (sfk k) i).1 (mnI (sfk k) i).2
    have sumI : ∀ {ι : Type} (T : Finset ι) (F : ι → ℝ → ℝ), (∀ i ∈ T, IntervalIntegrable (F i) volume s t) → IntervalIntegrable (fun r => ∑ i ∈ T, F i r) volume s t := fun T F h => by
      have := IntervalIntegrable.sum T h
      exact this.congr (fun r _ => Finset.sum_apply _ _ _)
    have AI : IntervalIntegrable (fun r => A ħ r c) volume s t := by
      rw [hA]
      exact (sumI _ _ fun (i : Fin (n ħ + 1)) _ => sumI _ _ fun k _ => one (fun r => c k (r, i * (L / ((n ħ : ℝ) + 1)))) (cst (hcc k).1 _) _ (mnI (sfk k) i).1 (mnI (sfk k) i).2).const_mul _
    refine ⟨AI, ?_, ?_, gI, mI⟩
    · have := (sumI Finset.univ _ fun (i : Fin (n ħ + 1)) _ => sumI Finset.univ _ fun k _ => mI i k).const_mul (L / ((n ħ : ℝ) + 1))
      refine this.congr (fun r _ => ?_)
      rw [hA]; simp only [add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    · have i1 := sumI Finset.univ _ fun (i : Fin (n ħ + 1)) _ => sumI Finset.univ _ fun k _ => one (fun r => μ r * c k (r, i * (L / ((n ħ : ℝ) + 1)))) (hμ.continuous.mul (cst (hcc k).1 _)) _ (stI i k).1 (stI i k).2
      have i2 := (sumI Finset.univ _ fun (i : Fin (n ħ + 1)) _ => sumI Finset.univ _ fun k _ => sumI Finset.univ _ fun l _ =>
        one (fun r => c k (r, i * (L / ((n ħ : ℝ) + 1))) * c l (r, i * (L / ((n ħ : ℝ) + 1)))) ((cst (hcc k).1 _).mul (cst (hcc l).1 _)) _ (mnI (siteF_gsq sχ k l) i).1 (mnI (siteF_gsq sχ k l) i).2).const_mul (1 / 2 * (L / ((n ħ : ℝ) + 1)))
      refine (i1.sub i2).congr (fun r _ => ?_)
      rw [hSt, hSq]; simp only [Finset.mul_sum, mul_assoc]
  have limI : Tendsto (fun ħ => ∫ r in s..t, R ħ r) (𝓝[>] 0) (𝓝 (∫ r in s..t, J r)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => D) ?_ ?_ intervalIntegrable_const (ae_of_all _ fun r hr => limR r (by rw [uIoc_of_le hst] at hr; exact Ioc_subset_Icc_self hr))
    · filter_upwards [intR] with ħ h
      have : IntervalIntegrable (fun r => R ħ r) volume s t := (h.2.1.neg.add h.2.2.1).congr (fun r _ => by rw [hR]; simp only [Pi.neg_apply]; ring)
      exact (intervalIntegrable_iff.1 this).aestronglyMeasurable
    · filter_upwards [bdR] with ħ h
      exact ae_of_all _ fun r hr => by rw [uIoc_of_le hst] at hr; exact h r (Ioc_subset_Icc_self hr)
  have limE : Tendsto (fun ħ => (lam t * A ħ t c - lam s * A ħ s c) + ∫ r in s..t, R ħ r) (𝓝[>] 0) (𝓝 (∫ r in s..t, J r)) := by
    have := (((zeroA t ⟨hst, le_rfl⟩).const_mul (lam t)).sub ((zeroA s hsI).const_mul (lam s))).add limI
    simpa using this
  rw [hJ] at limE
  filter_upwards [limE.eventually (lt_mem_nhds (sub_lt_self _ hε)), intR, H.sol, H.intT hs hst ht] with ħ hlim hint hsol hT
  obtain ⟨hħ, hq⟩ := hsol
  refine hlim.le.trans ?_
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = L / ((n ħ : ℝ) + 1) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hkap : a * (2 * kap L ħ (n ħ) / ħ) = ħ := by rw [ha, kap, dens₀]; field_simp
  obtain ⟨-, j1, j2, j3, j4⟩ := hint
  rw [← ha] at j3 j4
  -- the law of the means, summed
  have law : lam t * A ħ t c - lam s * A ħ s c = ∫ r in s..t, ((lam' r * A ħ r c + lam r * A ħ r ct) + lam r * (ħ * ∑ i : Fin (n ħ + 1), ∑ k, c k (r, i * a) * gcur (hk (n ħ) i k) (q ħ r))) := by
    have each : ∀ (i : Fin (n ħ + 1)) (k : Fin 3), lam t * c k (t, i * a) * mn (fk χ k) i (embU (n ħ) 1 (q ħ t)) - lam s * c k (s, i * a) * mn (fk χ k) i (embU (n ħ) 1 (q ħ s)) =
        ∫ r in s..t, ((lam' r * c k (r, i * a) + lam r * ct k (r, i * a)) * mn (fk χ k) i (embU (n ħ) 1 (q ħ r)) + 2 * kap L ħ (n ħ) / ħ * (lam r * c k (r, i * a) * gcur (hk (n ħ) i k) (q ħ r))) := fun i k => by
      have h1 := ps_law hL hħ hq hs hst ht (hk (n ħ) i k) (γ := fun r => lam r * c k (r, i * a)) (γ' := fun r => lam' r * c k (r, i * a) + lam r * ct k (r, i * a))
        (hlam.continuous.mul ((hcc k).1.comp (by fun_prop))) ((clam'.mul ((hcc k).1.comp (by fun_prop))).add (hlam.continuous.mul ((hcc k).2.1.comp (by fun_prop)))) fun r hr => (hlam' r).mul (hcd k r hr _).1
      simp only [ps_site] at h1
      rw [h1]
      exact intervalIntegral.integral_congr fun r _ => by ring
    have e1 : lam t * A ħ t c - lam s * A ħ s c = a * ∑ i : Fin (n ħ + 1), ∑ k, (lam t * c k (t, i * a) * mn (fk χ k) i (embU (n ħ) 1 (q ħ t)) - lam s * c k (s, i * a) * mn (fk χ k) i (embU (n ħ) 1 (q ħ s))) := by
      rw [hA]; simp only
      rw [← ha]
      simp only [Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    have ii : ∀ (i : Fin (n ħ + 1)) (k : Fin 3), IntervalIntegrable (fun r => (lam' r * c k (r, i * a) + lam r * ct k (r, i * a)) * mn (fk χ k) i (embU (n ħ) 1 (q ħ r)) + 2 * kap L ħ (n ħ) / ħ * (lam r * c k (r, i * a) * gcur (hk (n ħ) i k) (q ħ r))) volume s t := fun i k => (j4 i k).add ((j3 i k).const_mul _)
    rw [e1, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => each i k]
    rw [Finset.sum_congr rfl fun i _ => (intervalIntegral.integral_finsetSum fun k _ => ii i k).symm]
    have ii2 : ∀ i : Fin (n ħ + 1), IntervalIntegrable (fun r => ∑ k, ((lam' r * c k (r, i * a) + lam r * ct k (r, i * a)) * mn (fk χ k) i (embU (n ħ) 1 (q ħ r)) + 2 * kap L ħ (n ħ) / ħ * (lam r * c k (r, i * a) * gcur (hk (n ħ) i k) (q ħ r)))) volume s t := fun i => by
      have := IntervalIntegrable.sum Finset.univ fun k _ => ii i k
      exact this.congr (fun r _ => Finset.sum_apply _ _ _)
    rw [← intervalIntegral.integral_finsetSum fun i _ => ii2 i, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [hA]; simp only
    rw [← ha]
    simp only [Finset.sum_add_distrib, add_mul, mul_add, Finset.mul_sum]
    congr 1
    · congr 1 <;> exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      linear_combination (lam r * c k (r, i * a) * gcur (hk (n ħ) i k) (q ħ r)) * hkap
  have j5 : IntervalIntegrable (fun r => lam r * (ħ * ∑ i : Fin (n ħ + 1), ∑ k, c k (r, i * a) * gcur (hk (n ħ) i k) (q ħ r))) volume s t := by
    have h1 : ∀ i : Fin (n ħ + 1), IntervalIntegrable (fun r => ∑ k, lam r * c k (r, i * a) * gcur (hk (n ħ) i k) (q ħ r)) volume s t := fun i =>
      (IntervalIntegrable.sum Finset.univ fun k _ => j3 i k).congr (fun r _ => Finset.sum_apply _ _ _)
    have h3 : IntervalIntegrable (fun r => ∑ i : Fin (n ħ + 1), ∑ k, lam r * c k (r, i * a) * gcur (hk (n ħ) i k) (q ħ r)) volume s t := (IntervalIntegrable.sum Finset.univ fun i _ => h1 i).congr (fun r _ => Finset.sum_apply _ _ _)
    have h2 := h3.const_mul ħ
    refine h2.congr (fun r _ => ?_)
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [law]
  have iR : IntervalIntegrable (fun r => R ħ r) volume s t := (j1.neg.add j2).congr (fun r _ => by rw [hR]; simp only [Pi.neg_apply]; ring)
  rw [← intervalIntegral.integral_add (j1.add j5) iR]
  refine intervalIntegral.integral_mono_on hst ((j1.add j5).add iR) (hT _ _ _ (hlam.continuous.pow 2) (hμ.continuous.pow 2) (hlam.continuous.mul hμ.continuous)) fun r hr => ?_
  have h1 := lower_at (ħ := ħ) sχ hL (hk (n ħ)) (lam r) (μ r) (fun k i => c k (r, i * a)) (q ħ r)
  rw [← ha] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [hR, hSt, hSq]; simp only
  rw [← ha]; ring

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.lower
