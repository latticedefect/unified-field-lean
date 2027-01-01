import Vendor.Whole.Jan01.CrystalStep.Frame
import Vendor.Whole.Jan01.CrystalStep.Flux
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The first derivative of the columns of `SU(3)`, in the eight colours

At the pair `x0 = (e₀, e₁)` the matrix of a pair is `1`. Its first derivative `DF` there takes values in the skew matrices without trace (`DF_skew`, `DF_trace`), and with the derivative `DW` of what the
weight sees it loses nothing (`split_inj`): `12 = 8 + 4`.

* `io ξ = ∑ (ξ_c g_c − ξ̄_c g_c*)`: the eight colours as four complex numbers, `g_c` the gluons `C, S, CS, CS²`. `io_pr`: every skew matrix without trace is one. `nsq_io`: its size is `6 ∑ |ξ_c|²`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CrystalStep

open MeasureTheory StatementsV3 Matrix Real Filter Topology RH.WallFlux
open scoped ComplexConjugate

/-! ## The base pair -/

/-- The first two axes. -/
def x0 : Pr := (Pi.single 0 1, Pi.single 1 1)

theorem nq_single (i : Fin 3) : nq (Pi.single i 1) = 1 := by
  unfold nq; fin_cases i <;> simp [Fin.sum_univ_three]

theorem un_single (i : Fin 3) : un (Pi.single i 1) = Pi.single i 1 := by unfold un; rw [nq_single, sqrt_one, inv_one, one_smul]

theorem ip_x0 : ip (un x0.1) x0.2 = 0 := by
  have : un x0.1 = Pi.single 0 1 := un_single 0
  rw [this]; unfold ip x0; simp [Fin.sum_univ_three]

theorem ac_x0 : ac x0 = Pi.single 1 1 := by unfold ac; rw [ip_x0, zero_smul, sub_zero]; rfl

theorem good_x0 : Good x0 := good_of_minor (by simp [x0])

theorem fm_x0 : fm x0 = 1 := by
  have h1 : un x0.1 = Pi.single 0 1 := un_single 0
  have h2 : un (ac x0) = Pi.single 1 1 := by rw [ac_x0, un_single]
  have a1 : (1 : Fin 3) + 1 = 2 := rfl
  have a2 : (2 : Fin 3) + 1 = 0 := rfl
  have a3 : (1 : Fin 3) + 2 = 0 := rfl
  have a4 : (2 : Fin 3) + 2 = 1 := rfl
  ext i j
  rw [fm_apply, h1, h2]
  fin_cases i <;> fin_cases j <;> simp [cr, a1, a2, a3, a4]

theorem rt_x0 : rt x0 = 1 := Subtype.ext (by rw [coe_rt good_x0, fm_x0]; rfl)

theorem wc_x0 : wc x0 = 0 := by
  have h1 : nq x0.1 = 1 := nq_single 0
  unfold wc
  rw [h1, ac_x0, nq_single, ip_x0]
  funext k; fin_cases k <;> simp

/-! ## Smoothness there -/

theorem cd_nq {f : Pr → V3} {x : Pr} (hf : ContDiffAt ℝ 1 f x) : ContDiffAt ℝ 1 (fun y => nq (f y)) x := by
  unfold nq
  refine ContDiffAt.sum fun i _ => ?_
  exact (contDiffAt_pi.1 hf i).norm_sq ℝ

theorem cd_un {f : Pr → V3} {x : Pr} (hf : ContDiffAt ℝ 1 f x) (h : nq (f x) ≠ 0) : ContDiffAt ℝ 1 (fun y => un (f y)) x := by
  unfold un
  exact (((cd_nq hf).sqrt h).inv (sqrt_ne_zero'.2 (lt_of_le_of_ne (nq_nonneg _) (Ne.symm h)))).smul hf

theorem cd_conj {f : Pr → ℂ} {x : Pr} (hf : ContDiffAt ℝ 1 f x) : ContDiffAt ℝ 1 (fun y => conj (f y)) x :=
  Complex.conjCLE.contDiff.contDiffAt.comp x hf

theorem cd_ip {f g : Pr → V3} {x : Pr} (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) : ContDiffAt ℝ 1 (fun y => ip (f y) (g y)) x := by
  unfold ip
  exact ContDiffAt.sum fun i _ => (cd_conj (contDiffAt_pi.1 hf i)).mul (contDiffAt_pi.1 hg i)

theorem cd_u1 : ContDiffAt ℝ 1 (fun y : Pr => un y.1) x0 := cd_un contDiffAt_fst good_x0.1

theorem cd_ac : ContDiffAt ℝ 1 ac x0 := by
  unfold ac; exact contDiffAt_snd.sub ((cd_ip cd_u1 contDiffAt_snd).smul cd_u1)

theorem cd_u2 : ContDiffAt ℝ 1 (fun y : Pr => un (ac y)) x0 := cd_un cd_ac good_x0.2

/-- The entries of the matrix of a pair, as a function. -/
def ff (x : Pr) : Fin 3 → Fin 3 → ℂ := fun i j => fm x i j

theorem cd_ff : ContDiffAt ℝ 1 ff x0 := by
  refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
  have h1 := fun k => contDiffAt_pi.1 cd_u1 k
  have h2 := fun k => contDiffAt_pi.1 cd_u2 k
  fin_cases j
  · exact h1 i
  · exact h2 i
  · exact cd_conj (((h1 _).mul (h2 _)).sub ((h1 _).mul (h2 _)))

theorem cd_wc : ContDiffAt ℝ 1 wc x0 := by
  have h := cd_ip cd_u1 (contDiffAt_snd (𝕜 := ℝ) (n := 1) (p := x0))
  refine contDiffAt_pi.2 fun k => ?_
  fin_cases k
  · exact ((cd_nq contDiffAt_fst).sqrt good_x0.1).sub contDiffAt_const
  · exact ((cd_nq cd_ac).sqrt good_x0.2).sub contDiffAt_const
  · exact Complex.reCLM.contDiff.contDiffAt.comp x0 h
  · exact Complex.imCLM.contDiff.contDiffAt.comp x0 h

/-- The derivative of the matrix. -/
def DF : Pr →L[ℝ] (Fin 3 → Fin 3 → ℂ) := fderiv ℝ ff x0
/-- The derivative of what the weight sees. -/
def DW : Pr →L[ℝ] (Fin 4 → ℝ) := fderiv ℝ wc x0

theorem strict_ff : HasStrictFDerivAt ff DF x0 := cd_ff.hasStrictFDerivAt one_ne_zero
theorem strict_wc : HasStrictFDerivAt wc DW x0 := cd_wc.hasStrictFDerivAt one_ne_zero

/-! ## Along a line -/

theorem line_deriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Pr → W} {L : Pr →L[ℝ] W} (hf : HasStrictFDerivAt f L x0) (h : Pr) :
    HasDerivAt (fun t : ℝ => f (x0 + t • h)) (L h) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x0 + t • h) h 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x0
    simpa using this
  have h2 : HasFDerivAt f L (x0 + (0 : ℝ) • h) := by rw [zero_smul, add_zero]; exact hf.hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) h1

theorem line_ff (h : Pr) (i j : Fin 3) : HasDerivAt (fun t : ℝ => ff (x0 + t • h) i j) (DF h i j) 0 :=
  hasDerivAt_pi.1 (hasDerivAt_pi.1 (line_deriv strict_ff h) i) j

theorem line_wc (h : Pr) (k : Fin 4) : HasDerivAt (fun t : ℝ => wc (x0 + t • h) k) (DW h k) 0 := hasDerivAt_pi.1 (line_deriv strict_wc h) k

theorem ff_zero (h : Pr) (i j : Fin 3) : ff (x0 + (0 : ℝ) • h) i j = if i = j then 1 else 0 := by
  rw [zero_smul, add_zero]; show fm x0 i j = _; rw [fm_x0, Matrix.one_apply]

theorem wc_zero (h : Pr) (k : Fin 4) : wc (x0 + (0 : ℝ) • h) k = 0 := by rw [zero_smul, add_zero, wc_x0]; rfl

theorem near_good : ∀ᶠ x in 𝓝 x0, Good x := by
  have hc : Continuous fun x : Pr => x.1 0 * x.2 1 - x.1 1 * x.2 0 := by fun_prop
  have h := hc.continuousAt.eventually_ne (x := x0) (y := 0) (by simp [x0])
  exact h.mono fun x hx => good_of_minor (sub_ne_zero.1 hx)

theorem line_good (h : Pr) : ∀ᶠ t : ℝ in 𝓝 0, Good (x0 + t • h) := by
  have hc : Continuous fun t : ℝ => x0 + t • h := by fun_prop
  have := hc.tendsto 0
  rw [zero_smul, add_zero] at this
  exact this.eventually near_good

/-- A constant function near `0` has derivative `0`. -/
theorem deriv_const {f : ℝ → ℂ} {f' c : ℂ} (hf : HasDerivAt f f' 0) (h : ∀ᶠ t in 𝓝 (0 : ℝ), f t = c) : f' = 0 :=
  hf.unique ((hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq h)

theorem line_conj {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' 0) : HasDerivAt (fun t => conj (f t)) (conj f') 0 := hf.star

/-- **The derivative is skew.** -/
theorem DF_skew (h : Pr) (i j : Fin 3) : DF h i j = -conj (DF h j i) := by
  have d : HasDerivAt (fun t : ℝ => ∑ k, conj (ff (x0 + t • h) k i) * ff (x0 + t • h) k j)
      (∑ k, (conj (DF h k i) * ff (x0 + (0 : ℝ) • h) k j + conj (ff (x0 + (0 : ℝ) • h) k i) * DF h k j)) 0 :=
    HasDerivAt.fun_sum fun k _ => (line_conj (line_ff h k i)).mul (line_ff h k j)
  have h1 := deriv_const d (c := if i = j then 1 else 0) ((line_good h).mono fun t ht => by
    have hu := (Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 (fm_mem ht)).1)
    have := congrFun (congrFun hu i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this)
  simp only [ff_zero] at h1
  rw [Finset.sum_add_distrib] at h1
  simp only [apply_ite conj, map_one, map_zero, mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  linear_combination h1

/-- **The derivative has no trace.** -/
theorem DF_trace (h : Pr) : DF h 0 0 + DF h 1 1 + DF h 2 2 = 0 := by
  have l := line_ff h
  have d := ((((((l 0 0).mul (l 1 1)).mul (l 2 2)).sub (((l 0 0).mul (l 1 2)).mul (l 2 1))).sub (((l 0 1).mul (l 1 0)).mul (l 2 2))).add (((l 0 1).mul (l 1 2)).mul (l 2 0))).add
    (((l 0 2).mul (l 1 0)).mul (l 2 1)) |>.sub (((l 0 2).mul (l 1 1)).mul (l 2 0))
  have h1 := deriv_const d (c := 1) ((line_good h).mono fun t ht => by
    have hu := (Matrix.mem_specialUnitaryGroup_iff.1 (fm_mem ht)).2
    rw [Matrix.det_fin_three] at hu
    exact hu)
  simp only [ff_zero, Pi.mul_apply] at h1
  simp at h1
  linear_combination h1

/-- A pair is made of its columns and what the weight sees. -/
theorem rebuild {x : Pr} (h : Good x) (i : Fin 3) : x.1 i = ((wc x 0 : ℝ) + 1) * ff x i 0 ∧ x.2 i = ((wc x 2 : ℝ) + (wc x 3 : ℝ) * Complex.I) * ff x i 0 + ((wc x 1 : ℝ) + 1) * ff x i 1 := by
  have p1 : √(nq x.1) ≠ 0 := sqrt_ne_zero'.2 (lt_of_le_of_ne (nq_nonneg _) (Ne.symm h.1))
  have p2 : √(nq (ac x)) ≠ 0 := sqrt_ne_zero'.2 (lt_of_le_of_ne (nq_nonneg _) (Ne.symm h.2))
  have e1 : ff x i 0 = (((√(nq x.1))⁻¹ : ℝ) : ℂ) * x.1 i := by show un x.1 i = _; simp [un]
  have e2 : ff x i 1 = (((√(nq (ac x)))⁻¹ : ℝ) : ℂ) * ac x i := by show un (ac x) i = _; simp [un]
  have e3 : ((wc x 2 : ℝ) : ℂ) + (wc x 3 : ℝ) * Complex.I = ip (un x.1) x.2 := Complex.re_add_im _
  have e4 : ((wc x 0 : ℝ) : ℂ) + 1 = ((√(nq x.1) : ℝ) : ℂ) := by show (((√(nq x.1) - 1 : ℝ)) : ℂ) + 1 = _; push_cast; ring
  have e5 : ((wc x 1 : ℝ) : ℂ) + 1 = ((√(nq (ac x)) : ℝ) : ℂ) := by show (((√(nq (ac x)) - 1 : ℝ)) : ℂ) + 1 = _; push_cast; ring
  have c1 : ((√(nq x.1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast p1
  have c2 : ((√(nq (ac x)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast p2
  constructor
  · rw [e4, e1]; push_cast; rw [← mul_assoc, mul_inv_cancel₀ c1, one_mul]
  · rw [e3, e5, e2]; push_cast; rw [← mul_assoc, mul_inv_cancel₀ c2, one_mul]
    show x.2 i = ip (un x.1) x.2 * un x.1 i + (x.2 i - ip (un x.1) x.2 * un x.1 i); ring

/-- **The two derivatives together lose nothing.** -/
theorem split_inj {h : Pr} (h1 : DF h = 0) (h2 : DW h = 0) : h = 0 := by
  have w := line_wc h
  have l := line_ff h
  have z1 : ∀ i j, DF h i j = 0 := fun i j => by rw [h1]; rfl
  have z2 : ∀ k, DW h k = 0 := fun k => by rw [h2]; rfl
  have oc : ∀ k, HasDerivAt (fun t : ℝ => ((wc (x0 + t • h) k : ℝ) : ℂ)) 0 0 := fun k => by
    have := (w k).ofReal_comp; rwa [z2, Complex.ofReal_zero] at this
  have l0 : ∀ i j, HasDerivAt (fun t : ℝ => ff (x0 + t • h) i j) 0 0 := fun i j => by have := l i j; rwa [z1] at this
  have a : ∀ i, h.1 i = 0 := fun i => by
    have d1 : HasDerivAt (fun t : ℝ => (x0 + t • h).1 i) (h.1 i) 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (h.1 i)).const_add (x0.1 i)
      simpa using this
    have d2 := ((oc 0).add_const 1).mul (l0 i 0)
    rw [zero_mul, mul_zero, add_zero] at d2
    exact d1.unique (d2.congr_of_eventuallyEq ((line_good h).mono fun t ht => (rebuild ht i).1))
  have b : ∀ i, h.2 i = 0 := fun i => by
    have d1 : HasDerivAt (fun t : ℝ => (x0 + t • h).2 i) (h.2 i) 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (h.2 i)).const_add (x0.2 i)
      simpa using this
    have d2 := (((oc 2).add ((oc 3).mul_const Complex.I)).mul (l0 i 0)).add (((oc 1).add_const 1).mul (l0 i 1))
    simp only [zero_mul, mul_zero, add_zero] at d2
    exact d1.unique (d2.congr_of_eventuallyEq ((line_good h).mono fun t ht => (rebuild ht i).2))
  exact Prod.ext (funext a) (funext b)

end RH.CrystalStep
