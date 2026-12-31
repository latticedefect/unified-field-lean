import Vendor.Whole.Dec30.WaysJoins.RungForm
import Vendor.Whole.Dec25.EichlerNew.SharpSturm
import Vendor.Whole.Dec29.GLnGalois.LevelTwo
import Vendor.FLT.Theorems.Thm_CuspForm_exists_gamma0_four_apply_eq_eta_pow_mul

/-!
# The numbers of the rungs are a Hecke eigenform

Tom, 2026-12-30: "the split is frobius around the circle", "so it doing to be generlizated per rung", "prove if its not".

* **`rung_eigenform`**: `η(2z)¹²` is a normalised Hecke eigenform of weight 6 and level 4, and `N(m)/4` is its coefficient at `m`, with `N(m) = rungNum m` the number in the splitting on the rung `m` (`rung_split`). So `N(m)/4` is multiplicative at coprime numbers, and `a(p^{r+2}) = a(p) a(p^{r+1}) − p⁵ a(p^r)` at odd primes.
* `rung_cusp`: the form itself. The sum over the rungs at `2z` and `4 η(2z)¹²` have the same square (`rung_square`), so they agree up to a sign, and at `z = i` both are positive.
* `rung_even`: over the even rungs the number is 0, read off `rung_tau`.
* `hecke_rung`: at an odd prime `T_p` multiplies the coefficients by `N(p)/4`. **`zero_of_two`**: a cusp form of weight 6 on `Γ₀(4)` with the coefficients 0 at 0, 1, 2 is 0.

**Used by name.** `CuspForm.exists_gamma0_four_apply_eq_eta_pow_mul`, `CuspForm.heckeTLin`, `UpperHalfPlane.qCoeff_heckeT` (the Fermat tree); `RH.EichlerLink.IsNormalizedEigenformWt`; the proof of `RH.EichlerNew.cuspForm_eq_zero_of_coeff_lt`, repeated at level 4.

**Triviality check.** That `η(2z)¹²` is an eigenform is classical, since the space has one dimension. New is only that the numbers of the splitting are its coefficients.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

namespace RH.WaysJoins

open CongruenceSubgroup UpperHalfPlane ModularForm SlashInvariantForm Matrix.SpecialLinearGroup ConjAct ModularFormClass
open scoped MatrixGroups ModularForm Pointwise
open RH.EichlerLink (IsNormalizedEigenformWt)

/-! ## 1. A cusp form of weight 6 on `Γ₀(4)` is fixed by its coefficients at 0, 1 and 2 -/

/-- `Γ₀(4)` in `GL₂(ℝ)`. -/
abbrev G4 : Subgroup (GL (Fin 2) ℝ) := ((Gamma0 4 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

theorem index_four : (Gamma0 4).index = 6 := by
  rw [ModularCurve.Gamma0_index]; decide +kernel

theorem relIndex_G4 : G4.relIndex 𝒮ℒ = 6 := by
  rw [P2MW.S_ModularForm_sturm_bound_Gamma0.Subgroup.relIndex_map_mapGL_W2D, index_four]

theorem one_period : (1 : ℝ) ∈ G4.strictPeriods := by
  rw [CongruenceSubgroup.strictPeriods_Gamma0]; exact AddSubgroup.mem_zmultiples _

/-- **Sturm's bound for cusp forms of weight 6 on `Γ₀(4)`**: if the coefficients 0, 1, 2 vanish the form is 0. The proof is that of `RH.EichlerNew.cuspForm_eq_zero_of_coeff_lt`. -/
theorem zero_of_two (f : CuspForm (Gamma0 4) (((4 : ℕ) : ℤ) + 2)) (h : ∀ m, m < 3 → (qExpansion 1 f).coeff m = 0) : f = 0 := by
  classical
  obtain ⟨M, hM, hconj⟩ := Subgroup.IsArithmetic.exists_nat_mem_strictPeriods_conj G4
  have h1 := one_period
  set F := ModularForm.norm 𝒮ℒ f with hF
  have per : ∀ r : 𝒮ℒ, (M : ℝ) ∈ (toConjAct (r.1⁻¹)⁻¹ • G4).strictPeriods := fun r => by
    obtain ⟨γ, hγ⟩ := r.2
    rw [inv_inv, ← hγ]; exact hconj γ
  have hanalytic : ∀ q : 𝒮ℒ ⧸ G4.subgroupOf 𝒮ℒ, AnalyticAt ℂ (cuspFunction M (quotientFunc f q)) 0 := by
    intro q
    induction q using Quotient.inductionOn with
    | h r => exact ModularFormClass.analyticAt_cuspFunction_zero (ModularForm.translate f r.1⁻¹) (Nat.cast_pos.mpr hM) (per r)
  have hzero : ∀ q : 𝒮ℒ ⧸ G4.subgroupOf 𝒮ℒ, (qExpansion M (quotientFunc f q)).coeff 0 = 0 := by
    intro q
    induction q using Quotient.inductionOn with
    | h r => exact CuspFormClass.qExpansion_coeff_zero (CuspForm.translate f r.1⁻¹) (Nat.cast_pos.mpr hM) (per r)
  let _ : Fintype (𝒮ℒ ⧸ G4.subgroupOf 𝒮ℒ) := Fintype.ofFinite _
  have hprod : qExpansion M F = ∏ q : 𝒮ℒ ⧸ G4.subgroupOf 𝒮ℒ, qExpansion M (quotientFunc f q) := by
    rw [hF, ModularForm.coe_norm]
    exact UpperHalfPlane.qExpansion_prod Finset.univ fun q _ ↦ hanalytic q
  have hone : quotientFunc f (⟦1⟧ : 𝒮ℒ ⧸ G4.subgroupOf 𝒮ℒ) = ⇑f := by
    rw [quotientFunc_mk]; simp
  have hcard : Nat.card (𝒮ℒ ⧸ G4.subgroupOf 𝒮ℒ) = 6 := relIndex_G4
  obtain ⟨q0, hq0⟩ : ∃ q0 : 𝒮ℒ ⧸ G4.subgroupOf 𝒮ℒ, q0 ≠ ⟦1⟧ := by
    apply Fintype.exists_ne_of_one_lt_card
    rw [← Nat.card_eq_fintype_card, hcard]; norm_num
  have hord1 : ((M * 3 : ℕ) : ℕ∞) ≤ (qExpansion M (quotientFunc f (⟦1⟧ : 𝒮ℒ ⧸ G4.subgroupOf 𝒮ℒ))).order := by
    rw [hone]
    refine PowerSeries.nat_le_order _ _ fun n hn ↦ ?_
    have := UpperHalfPlane.qExpansion_coeff_nat_mul one_pos (SlashInvariantFormClass.periodic_comp_ofComplex f h1) (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) hM n
    rw [mul_one] at this
    rw [this]
    split_ifs with hd
    · exact h _ ((Nat.div_lt_iff_lt_mul hM).mpr (by rw [mul_comm]; exact hn))
    · rfl
  have hord2 : (1 : ℕ∞) ≤ (qExpansion M (quotientFunc f q0)).order := by
    have := PowerSeries.nat_le_order (qExpansion M (quotientFunc f q0)) 1 fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      exact hzero q0
    exact_mod_cast this
  have horder : ((M * 3 : ℕ) : ℕ∞) < (qExpansion M F).order := by
    rw [hprod, PowerSeries.order_prod]
    have hpair : ∑ q ∈ ({⟦1⟧, q0} : Finset (𝒮ℒ ⧸ G4.subgroupOf 𝒮ℒ)), (qExpansion M (quotientFunc f q)).order ≤ ∑ q, (qExpansion M (quotientFunc f q)).order :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair (Ne.symm hq0)] at hpair
    refine lt_of_lt_of_le ?_ ((add_le_add hord1 hord2).trans hpair)
    exact ENat.lt_add_one_iff (ENat.coe_ne_top _) |>.mpr le_rfl
  have hF0 : F = 0 := by
    refine ModularForm.levelOne_eq_zero_of_lt_order_qExpansion M hM F (lt_of_le_of_lt ?_ horder)
    rw [hcard]
    exact le_of_eq rfl
  rw [hF, ModularForm.norm_eq_zero_iff] at hF0
  ext τ
  exact congrFun hF0 τ

/-! ## 2. The form -/

/-- Twice a point of the upper half plane. -/
def twice (z : ℍ) : ℍ := ⟨2 * z, by simpa using z.im_pos⟩

/-- Dedekind's function is real on the imaginary axis. -/
theorem eta_real {t : ℝ} (ht : 0 < t) : (starRingEnd ℂ) (eta (Complex.I * t)) = eta (Complex.I * t) := by
  have q : ∀ h : ℝ, (starRingEnd ℂ) (Function.Periodic.qParam h (Complex.I * t)) = Function.Periodic.qParam h (Complex.I * t) := fun h => by
    rw [Function.Periodic.qParam, ← Complex.exp_conj]; congr 1
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring
  have n : ‖Function.Periodic.qParam 1 (Complex.I * t)‖ < 1 := by
    exact_mod_cast UpperHalfPlane.norm_qParam_lt_one 1 ⟨Complex.I * t, by simpa using ht⟩
  rw [eta, map_mul, q, (multipliable_one_sub_pow n).map_tprod (starRingEnd ℂ) Complex.continuous_conj]
  congr 1; refine tprod_congr fun k => ?_
  rw [map_sub, map_one, map_pow, q]

theorem twice_continuous : Continuous twice := by
  rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
  exact continuous_const.mul UpperHalfPlane.continuous_coe

/-- The product of the three theta functions is positive at `2i`. -/
theorem theta_pos : ∃ a : ℝ, 0 < a ∧ SPPort.H₂ ⟨Complex.I * (2 : ℝ), by simp⟩ * SPPort.H₃ ⟨Complex.I * (2 : ℝ), by simp⟩ * SPPort.H₄ ⟨Complex.I * (2 : ℝ), by simp⟩ = a := by
  have h2 := SPPort.H₂_imag_axis_pos.2 2 two_pos; have i2 := SPPort.H₂_imag_axis_pos.1 2 two_pos
  have h4 := SPPort.H₄_imag_axis_pos.2 2 two_pos; have i4 := SPPort.H₄_imag_axis_pos.1 2 two_pos
  simp only [Function.resToImagAxis, SPPort.ResToImagAxis, two_pos, dite_true] at h2 i2 h4 i4
  set x := SPPort.H₂ ⟨Complex.I * (2 : ℝ), by simp⟩ with hx
  set y := SPPort.H₄ ⟨Complex.I * (2 : ℝ), by simp⟩ with hy
  have j : SPPort.H₃ ⟨Complex.I * (2 : ℝ), by simp⟩ = x + y := (congrFun SPPort.jacobi_identity _).symm
  have ex : x = (x.re : ℝ) := by apply Complex.ext <;> simp [i2]
  have ey : y = (y.re : ℝ) := by apply Complex.ext <;> simp [i4]
  refine ⟨x.re * (x.re + y.re) * y.re, by positivity, ?_⟩
  rw [j, ex, ey]; push_cast; simp

/-- **The form of the rungs**: `η(2z)¹²` is a cusp form of weight 6 on `Γ₀(4)`, and its coefficients are a quarter of the numbers of the rungs. -/
theorem rung_cusp : ∃ g : CuspForm (Gamma0 4) (((4 : ℕ) : ℤ) + 2), (∀ z : ℍ, g z = eta (2 * z) ^ 12) ∧ ∀ m, qCoeff g m = rungNum m / 4 := by
  obtain ⟨f, hf⟩ := CuspForm.exists_gamma0_four_apply_eq_eta_pow_mul 0 12 0 (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
  obtain ⟨g, hg⟩ := RH.GLnGalois.exists_restrict (le_refl _) (show (((4 : ℕ) : ℤ) + 2) = (((0 + 12 + 0) / 2 : ℕ) : ℤ) by norm_num) f
  have ge : ∀ z : ℍ, g z = eta (2 * z) ^ 12 := fun z => by rw [hg, hf]; simp
  refine ⟨g, ge, ?_⟩
  -- the sum over the rungs at `2z`, and its square
  let F : ℍ → ℂ := fun z => SPPort.H₂ (twice z) * SPPort.H₃ (twice z) * SPPort.H₄ (twice z) / 4
  have cF : Continuous F := (((SPPort.mdifferentiable_H₂.continuous.comp twice_continuous).mul (SPPort.mdifferentiable_H₃.continuous.comp twice_continuous)).mul (SPPort.mdifferentiable_H₄.continuous.comp twice_continuous)).div_const 4
  have cg : Continuous fun z : ℍ => 4 * g z := continuous_const.mul (ModularFormClass.holo g).continuous
  have e0 : ∀ z : ℍ, eta (2 * z) ≠ 0 := fun z => eta_ne_zero (twice z).im_pos
  have sq : Set.EqOn (F ^ 2) ((fun z : ℍ => 4 * g z) ^ 2) Set.univ := fun z _ => by
    have s := rung_square (twice z)
    rw [(rung_theta (twice z)).tsum_eq] at s
    show (SPPort.H₂ (twice z) * SPPort.H₃ (twice z) * SPPort.H₄ (twice z) / 4) ^ 2 = (4 * g z) ^ 2
    rw [s, ge, ModularForm.discriminant, show ((twice z : ℍ) : ℂ) = 2 * z from rfl]; ring
  have eq : ∀ z, F z = 4 * g z := by
    rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq cF.continuousOn cg.continuousOn sq (fun {z} _ => mul_ne_zero (by norm_num) (by rw [ge]; exact pow_ne_zero _ (e0 z))) with h | h
    · exact fun z => h (Set.mem_univ z)
    · exfalso
      let i1 : ℍ := ⟨Complex.I * (1 : ℝ), by simp⟩
      have t2 : twice i1 = ⟨Complex.I * (2 : ℝ), by simp⟩ := UpperHalfPlane.ext (by show 2 * (Complex.I * ((1 : ℝ) : ℂ)) = Complex.I * ((2 : ℝ) : ℂ); push_cast; ring)
      obtain ⟨a, a0, ha⟩ := theta_pos
      have v := h (Set.mem_univ i1)
      have r := eta_real two_pos
      set w := eta (Complex.I * (2 : ℝ)) with hw
      have wr : w = (w.re : ℝ) := (Complex.conj_eq_iff_re.1 r).symm
      have w0 : w.re ≠ 0 := fun z => by
        have := e0 i1; rw [show (2 : ℂ) * (i1 : ℂ) = Complex.I * ((2 : ℝ) : ℂ) by show 2 * (Complex.I * ((1 : ℝ) : ℂ)) = _; push_cast; ring, ← hw, wr, z] at this; simp at this
      have v : (a : ℂ) / 4 = -(4 * (w.re : ℂ) ^ 12) := by
        rw [← ha, ← wr, ← t2]; refine v.trans ?_
        show -(4 * g i1) = _
        rw [ge, show (2 : ℂ) * (i1 : ℂ) = Complex.I * ((2 : ℝ) : ℂ) by show 2 * (Complex.I * ((1 : ℝ) : ℂ)) = _; push_cast; ring]
      have v : a / 4 = -(4 * w.re ^ 12) := by exact_mod_cast v
      have : 0 < w.re ^ 12 := by positivity
      linarith
  -- the coefficients
  intro m
  have an := ModularFormClass.analyticAt_cuspFunction_zero g one_pos one_period
  have c : ∀ z : ℍ, HasSum (fun m : ℕ => ((rungNum m : ℂ) / 4) • Function.Periodic.qParam 1 z ^ m) (g z) := fun z => by
    have s := (rung_theta (twice z)).div_const 4
    have e := eq z
    simp only [F] at e
    rw [e, mul_div_cancel_left₀ _ (by norm_num : (4 : ℂ) ≠ 0)] at s
    refine s.congr_fun fun m => ?_
    rw [smul_eq_mul, Function.Periodic.qParam, ← Complex.exp_nat_mul, show ((twice z : ℍ) : ℂ) = 2 * z from rfl, div_mul_eq_mul_div]
    congr 3; push_cast; ring
  exact (qExpansion_coeff_unique (f := g) one_pos an c m).symm

/-! ## 3. Hecke's relations -/

theorem rung_zero : rungNum 0 = 0 := by decide +kernel

/-- **Only the odd rungs have a number**: over the even ones it is 0. -/
theorem rung_even (k : ℕ) : rungNum (2 * k) = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have t := rung_tau (2 * k + 1)
    rw [if_neg (by omega), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at t
    have key : ∀ i ∈ Finset.range (2 * k + 1 + 1), i ≠ 1 → i ≠ 2 * k → (rungNum i : ℂ) * rungNum (2 * k + 1 - i) = 0 := fun i hi h1 h2 => by
      have := Finset.mem_range.1 hi
      rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
      · rw [ih j (by omega)]; simp
      · rw [show 2 * k + 1 - (2 * j + 1) = 2 * (k - j) by omega, ih (k - j) (by omega)]; simp
    rw [Finset.sum_eq_add 1 (2 * k) (by omega) (fun i hi h => key i hi h.1 h.2) (fun h => absurd (Finset.mem_range.2 (by omega)) h) (fun h => absurd (Finset.mem_range.2 (by omega)) h),
      show 2 * k + 1 - 1 = 2 * k by omega, show 2 * k + 1 - 2 * k = 1 by omega, rung_one] at t
    have : (rungNum (2 * k) : ℂ) = 0 := by push_cast at t; linear_combination t / 8
    exact_mod_cast this

/-- **`T_p` multiplies the form by its coefficient at `p`**, at every odd prime: the difference has the coefficients 0 at 0, 1, 2. -/
theorem hecke_rung (g : CuspForm (Gamma0 4) (((4 : ℕ) : ℤ) + 2)) (hg : ∀ m, qCoeff g m = rungNum m / 4) {p : ℕ} (hp : p.Prime) (hp4 : ¬ p ∣ 4) (m : ℕ) :
    ModularForm.coeffHeckeT (((4 : ℕ) : ℤ) + 2) p (qCoeff g) m = qCoeff g p * qCoeff g m := by
  have p2 : p ≠ 2 := by rintro rfl; exact hp4 (by norm_num)
  let f := CuspForm.heckeTLin (((4 : ℕ) : ℤ) + 2) hp hp4 g - qCoeff g p • g
  have an := ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_period
  have : Fact (IsCusp OnePoint.infty G4) := ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos one_period⟩
  have c : ∀ z : ℍ, HasSum (fun m : ℕ => (ModularForm.coeffHeckeT (((4 : ℕ) : ℤ) + 2) p (qCoeff g) m - qCoeff g p * qCoeff g m) • Function.Periodic.qParam 1 z ^ m) (f z) := fun z => by
    have h1 := ModularForm.hasSum_qExpansion one_pos (f := CuspForm.heckeTLin (((4 : ℕ) : ℤ) + 2) hp hp4 g) one_period z
    have h2 := (ModularForm.hasSum_qExpansion one_pos (f := g) one_period z).mul_left (qCoeff g p)
    refine (h1.sub h2).congr_fun fun n => ?_
    have h := UpperHalfPlane.qCoeff_heckeT (SlashInvariantFormClass.periodic_comp_ofComplex g one_period) (ModularFormClass.holo g) (ModularFormClass.bdd_at_infty g) (((4 : ℕ) : ℤ) + 2) hp.ne_zero n
    rw [CuspForm.coe_heckeTLin_apply, ← h]; simp only [smul_eq_mul, qCoeff]; ring
  have co := qExpansion_coeff_unique (f := f) one_pos an c
  have a0 : qCoeff g 0 = 0 := by rw [hg, rung_zero]; simp
  have a1 : qCoeff g 1 = 1 := by rw [hg, rung_one]; norm_num
  have ev : ∀ k, qCoeff g (2 * k) = 0 := fun k => by rw [hg, rung_even]; simp
  have a2 : qCoeff g 2 = 0 := ev 1
  have f0 : f = 0 := zero_of_two f fun n hn => by
    rw [← co n, ModularForm.coeffHeckeT_apply]
    interval_cases n
    · simp [a0]
    · rw [if_neg (by simpa using hp.one_lt.ne'), a1, one_mul]; ring
    · rw [if_neg (fun d => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 d)), ev p, a2]; ring
  have z := co m
  rw [f0] at z
  have z0 : (qExpansion 1 (⇑(0 : CuspForm (Gamma0 4) (((4 : ℕ) : ℤ) + 2)))).coeff m = 0 := by
    rw [FunLike.coe_zero, qExpansion_zero]; simp
  exact sub_eq_zero.1 (z.trans z0)

/-- **The numbers of the rungs are a Hecke eigenform.** `η(2z)¹²` is a normalised eigenform of weight 6 and level 4, and `N(m)/4` is its coefficient at `m`. -/
theorem rung_eigenform : ∃ g : CuspForm (Gamma0 4) (((4 : ℕ) : ℤ) + 2), (∀ z : ℍ, g z = eta (2 * z) ^ 12) ∧ (∀ m, qCoeff g m = rungNum m / 4) ∧ IsNormalizedEigenformWt (((4 : ℕ) : ℤ) + 2) 4 g := by
  obtain ⟨g, ge, hg⟩ := rung_cusp
  have a0 : qCoeff g 0 = 0 := by rw [hg, rung_zero]; simp
  have a1 : qCoeff g 1 = 1 := by rw [hg, rung_one]; norm_num
  have ev : ∀ k, 2 ∣ k → qCoeff g k = 0 := fun k h => by obtain ⟨j, rfl⟩ := h; rw [hg, rung_even]; simp
  have rel : ∀ {p : ℕ}, p.Prime → ¬ p ∣ 4 → ∀ m, qCoeff g (m * p) + (if p ∣ m then (p : ℂ) ^ (((4 : ℕ) : ℤ) + 2 - 1) * qCoeff g (m / p) else 0) = qCoeff g p * qCoeff g m := fun hp h m => hecke_rung g hg hp h m
  refine ⟨g, ge, hg, a1, ?_, fun p r hp h => ?_, fun p r hp h => ?_⟩
  · -- at coprime numbers, by the least prime factor
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro n co
      rcases Nat.lt_or_ge m 2 with hm | hm
      · interval_cases m
        · simp [a0]
        · rw [one_mul, a1, one_mul]
      · have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
        obtain ⟨k, hk⟩ := Nat.minFac_dvd m
        set p := m.minFac with hpd
        have k0 : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hk; omega
        have km : k < m := by rw [hk]; exact lt_mul_left k0 hp.one_lt
        have pn : p.Coprime n := Nat.Coprime.coprime_dvd_left (hk ▸ dvd_mul_right p k) co
        have kn : k.Coprime n := Nat.Coprime.coprime_dvd_left (hk ▸ dvd_mul_left k p) co
        by_cases p2 : p = 2
        · have d : 2 ∣ m := by rw [hk, p2]; exact dvd_mul_right 2 k
          rw [ev _ (d.mul_right n), ev _ d, zero_mul]
        · have p4 : ¬ p ∣ 4 := fun d => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from d)))
          have r1 := rel hp p4 k; have r2 := rel hp p4 (k * n)
          have i1 := ih k km n kn
          rw [show m * n = k * n * p by rw [hk]; ring, show m = k * p by rw [hk]; ring]
          by_cases d : p ∣ k
          · obtain ⟨l, rfl⟩ := d
            have l0 : l < m := lt_of_le_of_lt (Nat.le_mul_of_pos_left l hp.pos) km
            have i2 := ih l l0 n (Nat.Coprime.coprime_dvd_left (dvd_mul_left l p) kn)
            rw [if_pos (dvd_mul_right p l), Nat.mul_div_cancel_left l hp.pos] at r1
            rw [if_pos ((dvd_mul_right p l).mul_right n), mul_assoc p l n, Nat.mul_div_cancel_left _ hp.pos, ← mul_assoc p l n, i1, i2] at r2
            linear_combination r2 - qCoeff g n * r1
          · have d' : ¬ p ∣ k * n := fun h => d (pn.dvd_of_dvd_mul_right h)
            rw [if_neg d, add_zero] at r1; rw [if_neg d', add_zero, i1] at r2
            linear_combination r2 - qCoeff g n * r1
  · have t := rel hp h (p ^ (r + 1))
    rw [if_pos (dvd_pow_self p r.succ_ne_zero), show p ^ (r + 1) / p = p ^ r by rw [pow_succ, Nat.mul_div_cancel _ hp.pos], show p ^ (r + 1) * p = p ^ (r + 2) by ring] at t
    linear_combination t
  · obtain rfl : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h))
    rw [ev _ (dvd_pow_self 2 (by omega)), ev 2 dvd_rfl, zero_mul]

end RH.WaysJoins
