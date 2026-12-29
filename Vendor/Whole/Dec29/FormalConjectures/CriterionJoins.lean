import Vendor.Whole.Dec29.FormalConjectures.LiCriterion
import Vendor.Whole.Dec29.FormalConjectures.WeilCriterion
import Vendor.Whole.Nov03.FillM3M7
import Definitions.Def_RH_Jensen_DoorDeBruijn

/-!
# Formal Conjectures' Li and Weil criteria, joined to the tree's other forms

`LiCriterion.lean` and `WeilCriterion.lean` prove Formal Conjectures' statements from the tree. The tree had both
criteria already in its own normalisations; this file joins the objects.

**Weil.** Three forms of the Weil functional are in the tree:
* Connes's Weil distribution, Prove2me's `ConnesRZ.weilDistribution`, with the sealed criterion
  `RH.P2M.ConnesRZFrontier.weilPositive_iff_mathlib_RH`, in real form `RH.Plans.FillM3M7.Phi` and
  `Phi_conv_nonneg_of_RH` (`Vendor/Whole/Nov03/FillM3M7.lean`);
* the stationary Weil form of the Levinson door, `RH.LevinsonStep.weilS`, nonnegative under RH by the thesis's even
  sector and the odd sector (`RH.LevinsonEquiv.statPos_of_rh`);
* Formal Conjectures' `weilArchimedean + Σ' p, weilNonArchimedean p`.

`FillM3M7.Phi_conv_window` identifies the first with the thesis's window form on even windows. Here:
* **`cosTransform_autocorr_bump`**: `∫ A_u(t) cos(τt) dt = C_u(τ)² + S_u(τ)²` for every smooth `u` of compact support;
* **`phi_autocorr_eq_weilS`**: `Phi(A_u) = weilS u` for every such `u`, of either parity: Connes's distribution of a
  convolution square is the Levinson form;
* **`fc_sum_eq_neg_phi`**: for Formal Conjectures' test functions, their sum is `−Phi(g ⋆ g̃)`;
* **`weil_positivity_criterion_rhs_of_connes`**: Formal Conjectures' right side again, now from the sealed Connes
  criterion instead of the Levinson sectors.

**Li.** The tree's Keiper–Li coefficient `RH.DoorDeBruijn.LiXi.liCoeff n = Σ_ρ m_ρ Re(1 − (1 − 1/ρ)ⁿ)` runs over all
zeros of `ξ` with multiplicity (`RH.Connections.li_nonneg_iff_rh`); Formal Conjectures' `lambda n` runs over the zeros
above the axis, each once, doubled. **`lambda_le_liCoeff`**: `lambda n ≤ liCoeff n`, the difference being the
multiplicities beyond the first.
-/

set_option autoImplicit false

open Real MeasureTheory
open scoped ArithmeticFunction.sigma CompactlySupported Convolution ContDiff

namespace RH.FormalConjectures

open FC.Weil RH.Thesis RH.LevinsonStep RH.ConnesVSQuad RH.OddPrimeTwo

/-! ## Weil: Connes's distribution, the Levinson form, Formal Conjectures' sum -/

/-- **Wiener–Khinchin** for a smooth function of compact support: `∫ A_u(t) cos(τt) dt = C_u(τ)² + S_u(τ)²`. -/
theorem cosTransform_autocorr_bump {a b : ℝ} {u : ℝ → ℝ} (hu : IsBump a b u) (τ : ℝ) :
    cosTransform (autocorr u) τ = cosTransform u τ ^ 2 + sinTransform u τ ^ 2 := by
  have huc : Continuous u := hu.continuous
  have hcs : HasCompactSupport u := HasCompactSupport.intro (K := Set.Icc a b) isCompact_Icc fun w hw =>
    hu.support w (by rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw; exact hw)
  have hIc : Integrable (fun s => u s * Real.cos (τ * s)) :=
    (huc.mul (by fun_prop)).integrable_of_hasCompactSupport (hcs.mul_right (f' := fun s => Real.cos (τ * s)))
  have hIs : Integrable (fun s => u s * Real.sin (τ * s)) :=
    (huc.mul (by fun_prop)).integrable_of_hasCompactSupport (hcs.mul_right (f' := fun s => Real.sin (τ * s)))
  set H : ℝ → ℝ → ℝ := fun w t => u w * u (w + t) * Real.cos (τ * t) with hH
  have hHc : Continuous (Function.uncurry H) := by
    simp only [hH]
    fun_prop
  have hHs : HasCompactSupport (Function.uncurry H) := by
    refine HasCompactSupport.intro (K := Set.Icc a b ×ˢ Set.Icc (a - b) (b - a))
      (isCompact_Icc.prod isCompact_Icc) fun z hz => ?_
    simp only [Function.uncurry, hH]
    rw [Set.mem_prod, not_and_or] at hz
    by_cases h1 : z.1 ∈ Set.Icc a b
    · have hz2 : z.2 ∉ Set.Icc (a - b) (b - a) := hz.resolve_left (not_not.mpr h1)
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz2
      have hv0 : u (z.1 + z.2) = 0 := hu.support _ (by
        rcases hz2 with h | h
        · left; linarith [h1.2]
        · right; linarith [h1.1])
      rw [hv0]; ring
    · have hu0 : u z.1 = 0 := hu.support _ (by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at h1; exact h1)
      rw [hu0]; ring
  have hHi : Integrable (Function.uncurry H) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hHc.integrable_of_hasCompactSupport hHs
  have hinner : ∀ t, ∫ w, H w t = autocorr u t * Real.cos (τ * t) := by
    intro t
    simp only [hH]
    rw [integral_mul_const]
    rfl
  have hrow : ∀ w, ∫ t, H w t
      = u w * (cosTransform u τ * Real.cos (τ * w) + sinTransform u τ * Real.sin (τ * w)) := by
    intro w
    simp only [hH]
    have e1 : (fun t => u w * u (w + t) * Real.cos (τ * t))
        = fun t => (fun s => u w * (u s * Real.cos (τ * (s - w)))) (w + t) := by
      funext t
      simp only [add_sub_cancel_left]
      ring
    rw [e1, integral_add_left_eq_self (fun s => u w * (u s * Real.cos (τ * (s - w)))) w, integral_const_mul]
    congr 1
    have e2 : (fun s => u s * Real.cos (τ * (s - w)))
        = fun s => u s * Real.cos (τ * s) * Real.cos (τ * w) + u s * Real.sin (τ * s) * Real.sin (τ * w) := by
      funext s
      rw [mul_sub, Real.cos_sub]
      ring
    rw [e2, integral_add (hIc.mul_const _) (hIs.mul_const _), integral_mul_const, integral_mul_const]
    rfl
  calc cosTransform (autocorr u) τ = ∫ t, ∫ w, H w t := by
        unfold cosTransform
        congr 1
        funext t
        exact (hinner t).symm
    _ = ∫ w, ∫ t, H w t := (integral_integral_swap hHi).symm
    _ = ∫ w, u w * (cosTransform u τ * Real.cos (τ * w) + sinTransform u τ * Real.sin (τ * w)) := by
        congr 1
        funext w
        exact hrow w
    _ = cosTransform u τ * cosTransform u τ + sinTransform u τ * sinTransform u τ := by
        have e3 : (fun w => u w * (cosTransform u τ * Real.cos (τ * w) + sinTransform u τ * Real.sin (τ * w)))
            = fun w => cosTransform u τ * (u w * Real.cos (τ * w)) + sinTransform u τ * (u w * Real.sin (τ * w)) := by
          funext w
          ring
        rw [e3, integral_add (hIc.const_mul _) (hIs.const_mul _), integral_const_mul, integral_const_mul]
        rfl
    _ = cosTransform u τ ^ 2 + sinTransform u τ ^ 2 := by ring

/-- **Connes's Weil distribution of an autocorrelation is the Levinson form**: `Phi(A_u) = weilS u` for every smooth
`u` of compact support, of either parity. (`FillM3M7.Phi_conv_window` had it on even windows, against the thesis's
window form.) -/
theorem phi_autocorr_eq_weilS {a b : ℝ} {u : ℝ → ℝ} (hu : IsBump a b u) :
    RH.Plans.FillM3M7.Phi (autocorr u) = weilS u := by
  have hm := (RH.CrossPairing.integral_crossCorr_exp hu hu (-(1 / 2))).2
  have hp := (RH.CrossPairing.integral_crossCorr_exp hu hu (1 / 2)).2
  have hcc : RH.CrossPairing.crossCorr u u = autocorr u := rfl
  rw [hcc] at hm hp
  have h1 : ∫ t, autocorr u t * Real.exp (-t / 2) = poleP u * poleMoment u := by
    have e : (fun t => autocorr u t * Real.exp (-t / 2)) = fun t => autocorr u t * Real.exp (-(1 / 2) * t) := by
      funext t
      congr 2
      ring
    rw [e, hm]
    unfold poleP poleMoment
    congr 1
    · congr 1; funext w; congr 2; ring
    · congr 1; funext w; congr 2; ring
  have h2 : ∫ t, autocorr u t * Real.exp (t / 2) = poleP u * poleMoment u := by
    have e : (fun t => autocorr u t * Real.exp (t / 2)) = fun t => autocorr u t * Real.exp (1 / 2 * t) := by
      funext t
      congr 2
      ring
    rw [e, hp, mul_comm]
    unfold poleP poleMoment
    congr 1
    · congr 1; funext w; congr 2; ring
    · congr 1; funext w; congr 2; ring
  have h3 : (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
      (autocorr u (Real.log n) + autocorr u (-Real.log n))) = 2 * combS u := by
    unfold combS
    rw [← tsum_mul_left]
    congr 1
    funext n
    rw [autocorr_neg']
    ring
  have h4 : (1 / (2 * Real.pi)) * ∫ r, cosTransform (autocorr u) r * archKernel r
      = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), (cosTransform u τ ^ 2 + sinTransform u τ ^ 2) * archKernel τ := by
    set F : ℝ → ℝ := fun τ => (cosTransform u τ ^ 2 + sinTransform u τ ^ 2) * archKernel τ with hF
    have hc : ∀ τ, cosTransform u (-τ) = cosTransform u τ := by
      intro τ
      unfold cosTransform
      congr 1
      funext w
      rw [neg_mul, Real.cos_neg]
    have hs : ∀ τ, sinTransform u (-τ) = -sinTransform u τ := by
      intro τ
      unfold sinTransform
      rw [← integral_neg]
      congr 1
      funext w
      rw [neg_mul, Real.sin_neg]
      ring
    have hFe : ∀ τ, F (-τ) = F τ := by
      intro τ
      simp only [hF, hc, hs, RH.Plans.FillM3M7.archKernel_even, neg_sq]
    have hFa : ∀ τ, F |τ| = F τ := by
      intro τ
      rcases le_or_gt 0 τ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, hFe]
    have e : (fun r => cosTransform (autocorr u) r * archKernel r) = fun r => F |r| := by
      funext r
      rw [hFa, hF, cosTransform_autocorr_bump hu]
    rw [e, integral_comp_abs]
    field_simp
  unfold RH.Plans.FillM3M7.Phi weilS
  rw [h1, h2, h3, h4]
  ring

/-- `WeilParity.conv G G`, the convolution square of the tree's Weil-positivity statements, is the autocorrelation. -/
theorem wparity_conv_eq_autocorr (G : ℝ → ℝ) : RH.WeilParity.conv G G = autocorr G := by
  funext x
  rw [← autocorr_neg' G x]
  unfold RH.WeilParity.conv autocorr
  congr 1

/-- **Formal Conjectures' Weil sum is minus Connes's Weil distribution of `g ⋆ g̃`**, for their test functions. -/
theorem fc_sum_eq_neg_phi {g : C_c(ℝ, ℝ)} (hg : ContDiff ℝ ∞ g) (h : IsTestFunction g) :
    weilArchimedean (g ⋆ fun x ↦ g (-x)) + ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ fun x ↦ g (-x))
      = -RH.Plans.FillM3M7.Phi (RH.WeilParity.conv g g) := by
  set G : ℝ → ℝ := ⇑g with hG
  obtain ⟨R₀, hR₀⟩ := g.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  set R : ℝ := max R₀ 1 with hR
  have hR1 : 1 ≤ R := le_max_right _ _
  have hGz : ∀ w, R < |w| → G w = 0 := by
    intro w hw
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hR₀ hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    have : R₀ ≤ R := le_max_left _ _
    linarith
  set L : ℝ := 2 * R with hLdef
  have hL : 0 < L := by rw [hLdef]; linarith
  set u : ℝ → ℝ := shift R G with hu
  have hbump : IsBump 0 L u := by
    refine ⟨hg.comp (contDiff_id.sub contDiff_const), fun w hw => ?_⟩
    simp only [hu, shift]
    apply hGz
    rcases hw with hw | hw
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hconv : (g ⋆ fun x ↦ g (-x)) = autocorr u := by
    funext x
    rw [conv_neg_eq_autocorr G x, hu, autocorr_shift]
  have hphi : RH.Plans.FillM3M7.Phi (RH.WeilParity.conv G G) = weilS u := by
    have e : RH.WeilParity.conv G G = autocorr u := by
      rw [wparity_conv_eq_autocorr]
      funext s
      rw [hu, autocorr_shift]
    rw [e]
    exact phi_autocorr_eq_weilS hbump
  rw [hconv, hphi]
  have hAe : ∀ x, autocorr u (-x) = autocorr u x := autocorr_neg' u
  have hAz : ∀ x, L < x → autocorr u x = 0 := fun x hx => autocorr_eq_zero_of_gt hbump.support hx
  rw [weilArchimedean_eq hL hbump, primes_eq hAe hAz]
  have hpole : poleP u = 0 := by
    unfold poleP
    have e : (fun w => u w * exp (w / 2)) = fun w => exp (R / 2) * (G (w - R) * exp ((w - R) / 2)) := by
      funext w
      simp only [hu, shift]
      rw [show (w - R) / 2 = w / 2 + -(R / 2) by ring, exp_add, exp_neg]
      field_simp
    rw [e, integral_const_mul, integral_sub_right_eq_self (fun w => G w * exp (w / 2)) R, h.1, mul_zero]
  have hW := RH.CrossPairing.weilS_eq u
  rw [hpole, zero_mul, mul_zero, zero_add] at hW
  unfold combS at hW
  linarith

/-- **Formal Conjectures' `weil_positivity_criterion_rhs` from the sealed Connes criterion**
(`RH.P2M.ConnesRZFrontier.weilPositive_iff_mathlib_RH`, through `FillM3M7.Phi_conv_nonneg_of_RH`), a second proof
beside `weil_positivity_criterion_rhs`, which goes through the Levinson sectors. -/
theorem weil_positivity_criterion_rhs_of_connes {g : C_c(ℝ, ℝ)} (hg : ContDiff ℝ ∞ g) (h : IsTestFunction g) :
    weilArchimedean (g ⋆ fun x ↦ g (-x)) +
      ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) ≤ 0 := by
  rw [fc_sum_eq_neg_phi hg h]
  have := RH.Plans.FillM3M7.Phi_conv_nonneg_of_RH RH.riemann_hypothesis hg g.hasCompactSupport
  linarith

/-! ## Li: Formal Conjectures' `lambda` and the tree's Keiper–Li coefficient -/

section Li

open Complex RH.Thesis.Xi FC.RHEquivalents

/-- `Re(1 − (1 − 1/ρ̄)ⁿ) = Re(1 − (1 − 1/ρ)ⁿ)`. -/
theorem li_term_conj (ρ : ℂ) (n : ℕ) :
    (1 - (1 - 1 / (starRingEnd ℂ) ρ) ^ n).re = (1 - (1 - 1 / ρ) ^ n).re := by
  have e : (1 - (1 - 1 / (starRingEnd ℂ) ρ) ^ n) = starRingEnd ℂ (1 - (1 - 1 / ρ) ^ n) := by
    simp [map_sub, map_pow, map_div₀, map_one]
  rw [e, Complex.conj_re]

/-- Every zero of `ξ` is on the line (the tree's root). -/
theorem re_eq_half_of_xi {u : ℂ} (hu : xi u = 0) : u.re = 1 / 2 := by
  obtain ⟨hz, h0, h1⟩ := (xi_zero_iff_vendored u).1 hu
  refine RH.riemann_hypothesis u hz ?_ ?_
  · rintro ⟨n, rfl⟩
    simp at h0
    linarith
  · rintro rfl
    simp at h1

/-- **Formal Conjectures' Li number is at most the tree's Keiper–Li coefficient**: `lambda n ≤ liCoeff n`. Each zero
above the axis and its conjugate carry `2 Re(1 − wⁿ)` in `lambda n` and `(m_ρ + m_ρ̄) Re(1 − wⁿ)` in `liCoeff n`. -/
theorem lambda_le_liCoeff (n : ℕ) : lambda n ≤ RH.DoorDeBruijn.LiXi.liCoeff n := by
  set T : ℂ → ℝ := fun z => (1 - (1 - 1 / z) ^ n).re with hT
  set m : XiZeros → ℝ := fun u => (((xiDivisor u.val).toNat : ℕ) : ℝ) with hm
  set F : XiZeros → ℝ := fun u => m u * T u.val with hF
  have hT0 : ∀ u : XiZeros, 0 ≤ T u.val := fun u => by
    have := (term_bounds (re_eq_half_of_xi u.2) n).1
    simp only [hT]
    linarith
  have hm1 : ∀ u : XiZeros, 1 ≤ m u := fun u => by
    simp only [hm]
    exact_mod_cast RH.DoorDeBruijn.LiXi.xiZeroData.one_le_m u
  have hF0 : ∀ u, 0 ≤ F u := fun u => mul_nonneg (le_trans zero_le_one (hm1 u)) (hT0 u)
  have hFs : Summable F := by
    have hS := RH.DoorDeBruijn.LiXi.xiZeroData.summable.mul_left ((n : ℝ) ^ 2 / 2)
    refine Summable.of_nonneg_of_le hF0 (fun u => ?_) hS
    have hb := (term_bounds (re_eq_half_of_xi u.2) n).2
    have hm0 : 0 ≤ m u := le_trans zero_le_one (hm1 u)
    simp only [hF, hT]
    calc m u * (1 - (1 - 1 / u.val) ^ n).re ≤ m u * ((n : ℝ) ^ 2 * (1 / ‖u.val‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hm0
      _ = (n : ℝ) ^ 2 / 2 * ((((xiDivisor u.val).toNat : ℕ) : ℝ) / ‖u.val‖ ^ 2) := by
          simp only [hm]
          ring
  have hli : RH.DoorDeBruijn.LiXi.liCoeff n = ∑' u, F u := by
    unfold RH.DoorDeBruijn.LiXi.liCoeff RH.DoorDeBruijn.Li.ZeroData.lam
    congr 1
    funext u
    simp only [hF, hm, hT, RH.DoorDeBruijn.Li.wOf, one_div]
    rfl
  let i₁ : nontrivialPosZeros → XiZeros := fun ρ =>
    ⟨ρ.1, (xi_zero_iff_vendored ρ.1).2 ⟨ρ.2.2.2.2, ρ.2.1, ρ.2.2.1⟩⟩
  have hconj_mem : ∀ ρ : nontrivialPosZeros, xi ((starRingEnd ℂ) ρ.1) = 0 := fun ρ => by
    refine (xi_zero_iff_vendored _).2 ⟨?_, ?_, ?_⟩
    · rw [_root_.riemannZeta_conj, ρ.2.2.2.2, map_zero]
    · rw [Complex.conj_re]; exact ρ.2.1
    · rw [Complex.conj_re]; exact ρ.2.2.1
  let i₂ : nontrivialPosZeros → XiZeros := fun ρ => ⟨(starRingEnd ℂ) ρ.1, hconj_mem ρ⟩
  let j : nontrivialPosZeros ⊕ nontrivialPosZeros → XiZeros := Sum.elim i₁ i₂
  have hj : Function.Injective j := by
    rintro (a | a) (b | b) hab
    · have e : a.1 = b.1 := congrArg (fun u : XiZeros => u.val) hab
      exact congrArg Sum.inl (Subtype.ext e)
    · have e : a.1.im = ((starRingEnd ℂ) b.1).im := congrArg (fun u : XiZeros => (u.val).im) hab
      rw [Complex.conj_im] at e
      have ha := a.2.2.2.1
      have hb := b.2.2.2.1
      exfalso
      linarith
    · have e : ((starRingEnd ℂ) a.1).im = b.1.im := congrArg (fun u : XiZeros => (u.val).im) hab
      rw [Complex.conj_im] at e
      have ha := a.2.2.2.1
      have hb := b.2.2.2.1
      exfalso
      linarith
    · have e : (starRingEnd ℂ) a.1 = (starRingEnd ℂ) b.1 := congrArg (fun u : XiZeros => u.val) hab
      have e2 : a.1 = b.1 := by simpa using congrArg (starRingEnd ℂ) e
      exact congrArg Sum.inr (Subtype.ext e2)
  have hs1 : Summable (fun ρ : nontrivialPosZeros => F (i₁ ρ)) :=
    hFs.comp_injective (hj.comp Sum.inl_injective)
  have hs2 : Summable (fun ρ : nontrivialPosZeros => F (i₂ ρ)) :=
    hFs.comp_injective (hj.comp Sum.inr_injective)
  have hT1 : ∀ ρ : nontrivialPosZeros, T ρ.1 ≤ F (i₁ ρ) := fun ρ => by
    have h0 := hT0 (i₁ ρ)
    have h1 := hm1 (i₁ ρ)
    show T ρ.1 ≤ m (i₁ ρ) * T ρ.1
    nlinarith
  have hT2 : ∀ ρ : nontrivialPosZeros, T ρ.1 ≤ F (i₂ ρ) := fun ρ => by
    have h0 := hT0 (i₂ ρ)
    have h1 := hm1 (i₂ ρ)
    have hc : T (i₂ ρ).val = T ρ.1 := li_term_conj ρ.1 n
    show T ρ.1 ≤ m (i₂ ρ) * T (i₂ ρ).val
    rw [hc] at h0 ⊢
    nlinarith
  have hlam : lambda n = ∑' ρ : nontrivialPosZeros, (T ρ.1 + T ρ.1) := by
    unfold lambda
    congr 1
    funext ρ
    simp only [hT]
    ring
  have hsT : Summable (fun ρ : nontrivialPosZeros => T ρ.1 + T ρ.1) :=
    (summable_lambda_terms n).congr (fun ρ => by simp only [hT]; ring)
  calc lambda n = ∑' ρ : nontrivialPosZeros, (T ρ.1 + T ρ.1) := hlam
    _ ≤ ∑' ρ : nontrivialPosZeros, (F (i₁ ρ) + F (i₂ ρ)) :=
        Summable.tsum_le_tsum (fun ρ => add_le_add (hT1 ρ) (hT2 ρ)) hsT (hs1.add hs2)
    _ = ∑' ρ : nontrivialPosZeros, F (i₁ ρ) + ∑' ρ : nontrivialPosZeros, F (i₂ ρ) := Summable.tsum_add hs1 hs2
    _ = ∑' x, (F ∘ j) x := (Summable.tsum_sum (f := F ∘ j) hs1 hs2).symm
    _ ≤ ∑' u, F u := tsum_comp_le_tsum_of_inj hFs hF0 hj
    _ = RH.DoorDeBruijn.LiXi.liCoeff n := hli.symm

end Li

end RH.FormalConjectures

#print axioms RH.FormalConjectures.cosTransform_autocorr_bump
#print axioms RH.FormalConjectures.phi_autocorr_eq_weilS
#print axioms RH.FormalConjectures.fc_sum_eq_neg_phi
#print axioms RH.FormalConjectures.weil_positivity_criterion_rhs_of_connes
#print axioms RH.FormalConjectures.lambda_le_liCoeff
