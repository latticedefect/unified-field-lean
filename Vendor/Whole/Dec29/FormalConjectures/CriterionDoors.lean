import Vendor.Whole.Dec29.FormalConjectures.CriterionJoins
import Vendor.Nov03.DoorDeBruijn
import Theorems.Thm_RH_Shot_riemannZeta_ne_zero_of_real
import Theorems.Thm_RH_ConnectLeeYang_widen_core_iff_riemannHypothesis
import Theorems.Thm_RH_Connections_li_nonneg_iff_rh

/-!
# Formal Conjectures' Li and Weil criteria as doors of the tree

`li_criterion` and `weil_positivity_criterion` (`LiCriterion.lean`, `WeilCriterion.lean`) were proved as `iff_of_true`, both
sides from the tree's RH. Here each is proved as an equivalence in which neither direction uses the proof of RH, so that both
stand beside the tree's other doors:

* **Weil.** Forward: the hypothesis RH through Connes's criterion (`FillM3M7.Phi_conv_nonneg_of_RH`) and
  `fc_sum_eq_neg_phi`. Backward: a window `g` of level `x` with zero pole moment is a Formal Conjectures test function (its
  two pole moments agree because `g` is even), its Formal Conjectures sum is `−Phi(g ⋆ g) = −weilForm x g`
  (`FillM3M7.Phi_conv_window`), so the right side gives photon-free positivity, which is the leaf
  (`RH.Hub.leaf_iff_photonFree`, `leaf_iff_mathlibRH`). **`weil_positivity_criterion_door`**.
* **Li.** Forward: the hypothesis RH, Hardy's zero and the zero count, as in `li_criterion_rhs`. Backward: the zeros of `ξ`
  each once are zero data in the sense of the Keiper–Li door (`xiZeroSet`); ξ has no real zero in the strip
  (`RH.Shot.riemannZeta_ne_zero_of_real`), so its zeros are those above the axis and their conjugates, and its Li coefficient
  is Formal Conjectures' `lambda n` (`lam_eq_lambda`, the sum converging because `lambda n > 0`); the door
  (`RH.DoorDeBruijn.Li.re_ge_half_of_poly_lower_vendored`) then puts every zero right of the line, and `ξ(1 − s) = ξ(s)`
  puts it left. **`li_criterion_door`**.

Then both join the hub of equivalents: the integer widening step (`widen_core_iff_fc_weil`, `widen_core_iff_fc_li`), the
tree's Li coefficients (`li_nonneg_iff_fc_li`), Connes's criterion (`connes_iff_fc_weil`), and each other (`fc_weil_iff_fc_li`).
-/

set_option autoImplicit false

open Real MeasureTheory
open scoped ArithmeticFunction.sigma CompactlySupported Convolution ContDiff

namespace RH.FormalConjectures

open FC.Weil RH.Thesis RH.LevinsonStep

/-- Formal Conjectures' right side of `weil_positivity_criterion`. -/
def FCWeilPositive : Prop :=
  ∀ g : C_c(ℝ, ℝ), ContDiff ℝ ∞ g → IsTestFunction g →
    weilArchimedean (g ⋆ fun x ↦ g (-x)) + ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) ≤ 0

/-! ## Weil -/

/-- A window as a compactly supported continuous function. -/
noncomputable def windowCc {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : C_c(ℝ, ℝ) :=
  ⟨⟨g, hg.smooth.continuous⟩, RH.Plans.FillM3M7.win_cs hg⟩

/-- **Formal Conjectures' Weil positivity gives photon-free positivity**, with no use of RH. -/
theorem photonFree_of_fcWeil (hW : FCWeilPositive) : RH.Thesis.PhotonFree.PhotonFreePositivity := by
  intro x hx g hg hpm
  have hcoe : ((windowCc hg : C_c(ℝ, ℝ)) : ℝ → ℝ) = g := rfl
  have hcd : ContDiff ℝ ∞ (windowCc hg) := by rw [hcoe]; exact hg.smooth
  have htest : IsTestFunction (windowCc hg) := by
    rw [IsTestFunction, hcoe]
    refine ⟨?_, hpm⟩
    have e : (fun y => g y * exp (y / 2)) = fun y => (fun z => g z * exp (-z / 2)) (-y) := by
      funext y
      simp only [hg.even, neg_neg]
    rw [e]
    exact (integral_neg_eq_self (fun z => g z * Real.exp (-z / 2)) volume).trans hpm
  have h := hW (windowCc hg) hcd htest
  rw [fc_sum_eq_neg_phi hcd htest, hcoe, RH.Plans.FillM3M7.Phi_conv_window (by linarith) hg] at h
  linarith

/-- **RH from Formal Conjectures' Weil positivity**, through photon-free positivity and the hub. -/
theorem rh_of_fcWeil (hW : FCWeilPositive) : _root_.RiemannHypothesis :=
  RH.Hub.leaf_iff_mathlibRH.mp (RH.Hub.leaf_iff_photonFree.mpr (photonFree_of_fcWeil hW))

/-- **Formal Conjectures' Weil positivity from RH**, through Connes's criterion. -/
theorem fcWeil_of_rh (hRH : _root_.RiemannHypothesis) : FCWeilPositive := by
  intro g hg h
  rw [fc_sum_eq_neg_phi hg h]
  have := RH.Plans.FillM3M7.Phi_conv_nonneg_of_RH hRH hg g.hasCompactSupport
  linarith

/-- **Formal Conjectures' `weil_positivity_criterion` as a door**: neither direction uses the proof of RH. -/
theorem weil_positivity_criterion_door : _root_.RiemannHypothesis ↔ FCWeilPositive :=
  ⟨fcWeil_of_rh, rh_of_fcWeil⟩

/-! ## Li -/

noncomputable section Li

open Complex RH.Thesis.Xi FC.RHEquivalents

/-- Formal Conjectures' right side of `li_criterion`. -/
def FCLiPositive : Prop := ∀ n > 0, 0 < lambda n

/-- A zero above the axis, as a zero of `ξ`. -/
def upZero (ρ : nontrivialPosZeros) : XiZeros :=
  ⟨ρ.1, (xi_zero_iff_vendored ρ.1).2 ⟨ρ.2.2.2.2, ρ.2.1, ρ.2.2.1⟩⟩

theorem conj_mem_xi (ρ : nontrivialPosZeros) : xi ((starRingEnd ℂ) ρ.1) = 0 := by
  refine (xi_zero_iff_vendored _).2 ⟨?_, ?_, ?_⟩
  · rw [_root_.riemannZeta_conj, ρ.2.2.2.2, map_zero]
  · rw [Complex.conj_re]; exact ρ.2.1
  · rw [Complex.conj_re]; exact ρ.2.2.1

/-- Its conjugate, below the axis. -/
def downZero (ρ : nontrivialPosZeros) : XiZeros := ⟨(starRingEnd ℂ) ρ.1, conj_mem_xi ρ⟩

/-- The zeros above the axis and their conjugates. -/
def bothZeros : nontrivialPosZeros ⊕ nontrivialPosZeros → XiZeros := Sum.elim upZero downZero

theorem bothZeros_injective : Function.Injective bothZeros := by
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

/-- Every zero of `ξ` is above or below the axis: `ζ` has no real zero in `(0, 1)`. -/
theorem bothZeros_surjective : Function.Surjective bothZeros := by
  intro u
  obtain ⟨hz, h0, h1⟩ := (xi_zero_iff_vendored u.val).1 u.2
  rcases lt_trichotomy u.val.im 0 with hneg | hzero | hpos
  · refine ⟨Sum.inr ⟨(starRingEnd ℂ) u.val, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [Complex.conj_re]; exact h0
    · rw [Complex.conj_re]; exact h1
    · rw [Complex.conj_im]; linarith
    · rw [_root_.riemannZeta_conj, hz, map_zero]
    · apply Subtype.ext
      simp [bothZeros, downZero]
  · exfalso
    have hu : u.val = ((u.val.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hzero]
    exact RH.Shot.riemannZeta_ne_zero_of_real u.val.re h0 h1 (by rw [← hu]; exact hz)
  · exact ⟨Sum.inl ⟨u.val, h0, h1, hpos, hz⟩, Subtype.ext rfl⟩

/-- The zeros of `ξ`, each once, as zero data of the Keiper–Li door. -/
def xiZeroSet : RH.DoorDeBruijn.Li.ZeroData XiZeros where
  ρ u := u.val
  m _ := 1
  ne_zero u := RH.DoorDeBruijn.LiXi.xiZeroData.ne_zero u
  re_abs_le u := RH.DoorDeBruijn.LiXi.xiZeroData.re_abs_le u
  one_le_m _ := le_rfl
  summable := by simpa using xiZeros_summable_inv_sq_vendored

/-- **The Li coefficient of `ξ`'s zeros counted once is Formal Conjectures' `lambda n`**, whenever their sum converges. -/
theorem lam_eq_lambda {n : ℕ} (hs : Summable (fun ρ : nontrivialPosZeros => 2 * (1 - (1 - 1 / ρ.1) ^ n).re)) :
    xiZeroSet.lam n = lambda n := by
  set T : ℂ → ℝ := fun z => (1 - (1 - 1 / z) ^ n).re with hT
  have hTc : ∀ ρ : nontrivialPosZeros, T (downZero ρ).val = T ρ.1 := fun ρ => li_term_conj ρ.1 n
  have hs1 : Summable (fun ρ : nontrivialPosZeros => T (upZero ρ).val) := by
    refine (hs.mul_left (1 / 2)).congr (fun ρ => ?_)
    simp only [hT, upZero]
    ring
  have hs2 : Summable (fun ρ : nontrivialPosZeros => T (downZero ρ).val) :=
    hs1.congr (fun ρ => (hTc ρ).symm)
  let e : nontrivialPosZeros ⊕ nontrivialPosZeros ≃ XiZeros :=
    Equiv.ofBijective bothZeros ⟨bothZeros_injective, bothZeros_surjective⟩
  have hlam : xiZeroSet.lam n = ∑' u : XiZeros, T u.val := by
    unfold RH.DoorDeBruijn.Li.ZeroData.lam
    congr 1
    funext u
    simp [xiZeroSet, RH.DoorDeBruijn.Li.wOf, hT, one_div]
  calc xiZeroSet.lam n = ∑' u : XiZeros, T u.val := hlam
    _ = ∑' c, T (e c).val := (e.tsum_eq (fun u : XiZeros => T u.val)).symm
    _ = ∑' ρ, T (upZero ρ).val + ∑' ρ, T (downZero ρ).val :=
        Summable.tsum_sum (f := fun c => T (e c).val) hs1 hs2
    _ = ∑' ρ, (T (upZero ρ).val + T (downZero ρ).val) := (Summable.tsum_add hs1 hs2).symm
    _ = lambda n := by
        unfold lambda
        congr 1
        funext ρ
        rw [hTc]
        simp only [hT, upZero]
        ring

/-- **RH from Formal Conjectures' Li positivity**, through the Keiper–Li door, with no use of RH. -/
theorem rh_of_fcLi (h : FCLiPositive) : _root_.RiemannHypothesis := by
  have hC : ∃ (C : ℝ) (K : ℕ), ∀ n : ℕ, -C * ((n : ℝ) + 1) ^ K ≤ xiZeroSet.lam n := by
    refine ⟨0, 0, fun n => ?_⟩
    simp only [neg_zero, zero_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · unfold RH.DoorDeBruijn.Li.ZeroData.lam
      simp
    · have hpos := h n hn
      have hs : Summable (fun ρ : nontrivialPosZeros => 2 * (1 - (1 - 1 / ρ.1) ^ n).re) := by
        by_contra hns
        have h0 : lambda n = 0 := by
          unfold lambda
          exact tsum_eq_zero_of_not_summable hns
        linarith
      rw [lam_eq_lambda hs]
      exact hpos.le
  have hre := RH.DoorDeBruijn.Li.re_ge_half_of_poly_lower_vendored xiZeroSet hC
  have hth : RH.Thesis.RiemannHypothesis := by
    intro s hs
    have hxi : xi s = 0 := (xi_zero_iff_vendored s).2 hs
    have hxi' : xi (1 - s) = 0 := by rw [RH.Thesis.Reflection.xi_one_sub]; exact hxi
    have h1 : 1 / 2 ≤ s.re := hre ⟨s, hxi⟩
    have h2 : 1 / 2 ≤ (1 - s).re := hre ⟨1 - s, hxi'⟩
    rw [Complex.sub_re, Complex.one_re] at h2
    linarith
  exact RH.Hub.leaf_iff_mathlibRH.1 (RH.Hub.leaf_iff_thesisRH.2 hth)

/-- Under the hypothesis RH, every nontrivial zero above the axis is on the line. -/
theorem re_eq_half_of_mem_of (hRH : _root_.RiemannHypothesis) {ρ : ℂ} (h : ρ ∈ nontrivialPosZeros) :
    ρ.re = 1 / 2 := by
  obtain ⟨h0, h1, -, hz⟩ := h
  refine hRH ρ hz ?_ ?_
  · rintro ⟨n, rfl⟩
    simp at h0
    linarith
  · rintro rfl
    simp at h1

/-- **Formal Conjectures' Li positivity from RH**: the hypothesis RH, Hardy's zero and the zero count. -/
theorem fcLi_of_rh (hRH : _root_.RiemannHypothesis) : FCLiPositive := by
  intro n hn
  have hsum : Summable (fun ρ : nontrivialPosZeros => 2 * (1 - (1 - 1 / ρ.1) ^ n).re) := by
    have hG := summable_inv_sq_pos.mul_left ((n : ℝ) ^ 2)
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) hG
    · exact (term_bounds (re_eq_half_of_mem_of hRH ρ.2) n).1
    · exact (term_bounds (re_eq_half_of_mem_of hRH ρ.2) n).2
  obtain ⟨t, htn, hz⟩ := RH.Hardy.hardy_zeta_vendored (n : ℝ)
  set ρ₀ : ℂ := 1 / 2 + (t : ℂ) * I with hρ₀
  have hre : ρ₀.re = 1 / 2 := by simp [hρ₀]
  have him : ρ₀.im = t := by simp [hρ₀]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 1 ≤ t := by linarith
  have hmem : ρ₀ ∈ nontrivialPosZeros :=
    ⟨by rw [hre]; norm_num, by rw [hre]; norm_num, by rw [him]; linarith, hz⟩
  have hρ0 : ρ₀ ≠ 0 := fun h => by rw [h] at hre; norm_num at hre
  set w : ℂ := 1 - 1 / ρ₀ with hw_def
  have hw := norm_one_sub_inv_eq_one hre
  have hw1 : w ≠ 1 := by
    intro h
    have : 1 / ρ₀ = 0 := by rw [hw_def] at h; linear_combination -h
    exact hρ0 (by simpa using this)
  have hclose : ‖1 - w‖ ≤ 1 / n := by
    rw [hw_def, sub_sub_cancel, norm_div, norm_one]
    have hge : (n : ℝ) ≤ ‖ρ₀‖ := by
      have : |ρ₀.im| ≤ ‖ρ₀‖ := Complex.abs_im_le_norm ρ₀
      rw [him, abs_of_pos (by linarith)] at this
      linarith
    exact one_div_le_one_div_of_le (by positivity) hge
  have hpow := pow_ne_one_of_close hw hw1 hn hclose
  have hwn : ‖w ^ n‖ = 1 := by rw [norm_pow, hw, one_pow]
  have hpos : 0 < 2 * (1 - w ^ n).re := by
    rw [two_re_one_sub_eq hwn]
    have : (1 : ℂ) - w ^ n ≠ 0 := sub_ne_zero.mpr (Ne.symm hpow)
    positivity
  have hnn : ∀ ρ : nontrivialPosZeros, 0 ≤ 2 * (1 - (1 - 1 / ρ.1) ^ n).re :=
    fun ρ => (term_bounds (re_eq_half_of_mem_of hRH ρ.2) n).1
  have hle := hsum.le_tsum ⟨ρ₀, hmem⟩ (fun j _ => hnn j)
  exact lt_of_lt_of_le hpos hle

/-- **Formal Conjectures' `li_criterion` as a door**: neither direction uses the proof of RH. -/
theorem li_criterion_door : _root_.RiemannHypothesis ↔ FCLiPositive :=
  ⟨fcLi_of_rh, rh_of_fcLi⟩

end Li

/-! ## The hub -/

/-- The integer widening step is Formal Conjectures' Weil positivity. -/
theorem widen_core_iff_fc_weil :
    (∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) ↔ FCWeilPositive :=
  RH.ConnectLeeYang.widen_core_iff_riemannHypothesis.trans weil_positivity_criterion_door

/-- The integer widening step is Formal Conjectures' Li positivity. -/
theorem widen_core_iff_fc_li :
    (∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) ↔ FCLiPositive :=
  RH.ConnectLeeYang.widen_core_iff_riemannHypothesis.trans li_criterion_door

/-- The tree's Keiper–Li positivity (zeros with multiplicity) is Formal Conjectures' (zeros once). -/
theorem li_nonneg_iff_fc_li : (∀ n : ℕ, 0 ≤ RH.DoorDeBruijn.LiXi.liCoeff n) ↔ FCLiPositive :=
  RH.Connections.li_nonneg_iff_rh.trans li_criterion_door

/-- Connes's criterion (complex test functions, pole included) is Formal Conjectures' Weil positivity. -/
theorem connes_iff_fc_weil :
    (∀ g : ℝ → ℂ, ConnesRZ.IsTest g →
      0 ≤ (ConnesRZ.weilDistribution (ConnesRZ.conv g (ConnesRZ.starInv g))).re) ↔ FCWeilPositive :=
  RH.P2M.ConnesRZFrontier.weilPositive_iff_mathlib_RH.trans weil_positivity_criterion_door

/-- Formal Conjectures' two criteria are each other. -/
theorem fc_weil_iff_fc_li : FCWeilPositive ↔ FCLiPositive :=
  weil_positivity_criterion_door.symm.trans li_criterion_door

end RH.FormalConjectures

#print axioms RH.FormalConjectures.photonFree_of_fcWeil
#print axioms RH.FormalConjectures.weil_positivity_criterion_door
#print axioms RH.FormalConjectures.lam_eq_lambda
#print axioms RH.FormalConjectures.rh_of_fcLi
#print axioms RH.FormalConjectures.li_criterion_door
#print axioms RH.FormalConjectures.widen_core_iff_fc_weil
#print axioms RH.FormalConjectures.widen_core_iff_fc_li
#print axioms RH.FormalConjectures.li_nonneg_iff_fc_li
#print axioms RH.FormalConjectures.connes_iff_fc_weil
#print axioms RH.FormalConjectures.fc_weil_iff_fc_li
