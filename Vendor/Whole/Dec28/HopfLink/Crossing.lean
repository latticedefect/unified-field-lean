import Vendor.Whole.Dec28.HopfLink.NearCrossing
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The linking number changes by one when two curves cross

Tom, 2026-12-28: "Prove the total jumps by one when they cross".

* `Family Γ Δ`: two closed curves that move, of class `C²` in the time `s` and the parameter together. **`link_const`**: while they do not touch, Gauss's integral stays the same (`deform`).
* `Crossing Γ Δ S t₀ u₀`: during `|s| ≤ S` they touch at `s = 0` only, in the one point `Γ 0 t₀ = Δ 0 u₀`. `speed`: `c · (a × b)`, with `a`, `b` the directions of the curves there and `c` the speed of the first against
  the second. It is not zero when the curves really pass through each other.
* **`crossing_jump`**: then the linking number after the crossing minus the one before is the sign of `speed`: `1` or `−1`.

The proof: `4π` times the linking number is the integral of two straight wires (`two_wires`, which goes from `−2π` to `2π`) and a rest. By `near` the rest has an element of at most `C/ρ`, which can be integrated, so the
rest is continuous through the crossing.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HopfLink

open Set MeasureTheory Filter Topology

/-- Two closed curves that move. -/
structure Family (Γ Δ : ℝ → ℝ → V3) : Prop where
  smooth₁ : ContDiff ℝ 2 fun p : ℝ × ℝ => Γ p.1 p.2
  smooth₂ : ContDiff ℝ 2 fun p : ℝ × ℝ => Δ p.1 p.2
  closed₁ : ∀ s t, Γ s (t + 2 * Real.pi) = Γ s t
  closed₂ : ∀ s t, Δ s (t + 2 * Real.pi) = Δ s t

/-- The derivative along the curve, as a derivative in two variables. -/
theorem slice_deriv {Γ : ℝ → ℝ → V3} (h : ContDiff ℝ 2 fun p : ℝ × ℝ => Γ p.1 p.2) (s t : ℝ) : HasDerivAt (Γ s) (fderiv ℝ (fun p : ℝ × ℝ => Γ p.1 p.2) (s, t) (0, 1)) t := by
  have d := (h.differentiable (by norm_num) (s, t)).hasFDerivAt
  have l : HasDerivAt (fun t : ℝ => (s, t)) ((0 : ℝ), (1 : ℝ)) t := (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  exact d.comp_hasDerivAt t l

theorem slice_smooth {Γ : ℝ → ℝ → V3} (h : ContDiff ℝ 2 fun p : ℝ × ℝ => Γ p.1 p.2) : ContDiff ℝ 1 fun p : ℝ × ℝ => deriv (Γ p.1) p.2 := by
  have e : (fun p : ℝ × ℝ => deriv (Γ p.1) p.2) = fun p => fderiv ℝ (fun p : ℝ × ℝ => Γ p.1 p.2) p (0, 1) := funext fun p => (slice_deriv h p.1 p.2).deriv
  rw [e]
  exact (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem slice {Γ : ℝ → ℝ → V3} (h : ContDiff ℝ 2 fun p : ℝ × ℝ => Γ p.1 p.2) (s : ℝ) : ContDiff ℝ 2 (Γ s) := h.comp (contDiff_const.prodMk contDiff_id)

theorem Family.pair {Γ Δ : ℝ → ℝ → V3} (F : Family Γ Δ) {s : ℝ} (h : ∀ t u, Γ s t ≠ Δ s u) : Pair (Γ s) (Δ s) :=
  ⟨(slice F.smooth₁ s).of_le (by norm_num), (slice F.smooth₂ s).of_le (by norm_num), F.closed₁ s, F.closed₂ s, h⟩

/-! ## 1. Between crossings -/

theorem square_iter {g : ℝ → ℝ → ℝ} (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) : ∫ x in Icc (0 : Fin 2 → ℝ) (fun _ => 2 * Real.pi), g (x 0) (x 1) = ∫ t in (0 : ℝ)..2 * Real.pi, ∫ u in (0 : ℝ)..2 * Real.pi, g t u := by
  have hπ := Real.two_pi_pos
  have mp := volume_preserving_finTwoArrow ℝ
  have hQ : Icc (0 : Fin 2 → ℝ) (fun _ => 2 * Real.pi) = MeasurableEquiv.finTwoArrow ⁻¹' (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    ext z
    simp only [mem_preimage, mem_prod, mem_Icc, Pi.le_def, Fin.forall_fin_two, MeasurableEquiv.finTwoArrow_apply, Pi.zero_apply]
    tauto
  have hi : IntegrableOn (fun z : ℝ × ℝ => g z.1 z.2) (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) (volume.prod volume) := hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have e := mp.setIntegral_preimage_emb MeasurableEquiv.finTwoArrow.measurableEmbedding (fun z : ℝ × ℝ => g z.1 z.2) (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi))
  rw [hQ]
  refine e.trans ((setIntegral_prod _ hi).trans ?_)
  rw [intervalIntegral.integral_of_le hπ.le, integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  simp only
  rw [intervalIntegral.integral_of_le hπ.le, integral_Icc_eq_integral_Ioc]

theorem along' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {p : E} (hg : DifferentiableAt ℝ g p) (v : E) :
    HasDerivAt (fun τ : ℝ => g (p + τ • v)) (fderiv ℝ g p v) 0 := by
  have h1 : HasDerivAt (fun τ : ℝ => p + τ • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h2 : HasFDerivAt g (fderiv ℝ g p) (p + (0 : ℝ) • v) := by rw [zero_smul, add_zero]; exact hg.hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) h1

/-- **While the curves do not touch their linking number stays the same.** -/
theorem link_const {Γ Δ : ℝ → ℝ → V3} (F : Family Γ Δ) {s₁ s₂ : ℝ} (h12 : s₁ ≤ s₂) (h : ∀ s ∈ Icc s₁ s₂, ∀ t u, Γ s t ≠ Δ s u) : gaussLink (Γ s₂) (Δ s₂) = gaussLink (Γ s₁) (Δ s₁) := by
  let r : (Fin 3 → ℝ) → V3 := fun p => Γ (s₁ + p 0) (p 1) - Δ (s₁ + p 0) (p 2)
  have pr : ∀ i : Fin 3, ContDiff ℝ 2 fun p : Fin 3 → ℝ => p i := fun i => contDiff_apply ℝ ℝ i
  have hr : ContDiff ℝ 2 r := (F.smooth₁.comp ((contDiff_const.add (pr 0)).prodMk (pr 1))).sub (F.smooth₂.comp ((contDiff_const.add (pr 0)).prodMk (pr 2)))
  have D := deform (r := r) (S := s₂ - s₁) (by linarith) (fun p h0 h1 => ⟨hr.contDiffAt, sub_ne_zero.2 (h _ ⟨by linarith, by linarith⟩ _ _)⟩)
    (fun p => by simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; simp [F.closed₁]) (fun p => by simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; simp [F.closed₂])
  have fl : ∀ (σ : ℝ) (z : Fin 2 → ℝ), flux r 0 (Fin.insertNth 0 σ z) = -W (Γ (s₁ + σ) (z 0) - Δ (s₁ + σ) (z 1)) (deriv (Γ (s₁ + σ)) (z 0)) (deriv (Δ (s₁ + σ)) (z 1)) := fun σ z => by
    set p : Fin 3 → ℝ := Fin.insertNth 0 σ z with hpd
    have p0 : p 0 = σ := rfl
    have p1 : p 1 = z 0 := rfl
    have p2 : p 2 = z 1 := rfl
    have dr := hr.differentiable (by norm_num) p
    have e1 : fderiv ℝ r p (ee 1) = deriv (Γ (s₁ + σ)) (z 0) := by
      have b := ((slice_deriv F.smooth₁ (s₁ + σ) (z 0 + 0)).comp_const_add (z 0) 0).sub_const (Δ (s₁ + σ) (z 1))
      have e : (fun τ : ℝ => r (p + τ • ee 1)) = fun τ => Γ (s₁ + σ) (z 0 + τ) - Δ (s₁ + σ) (z 1) := funext fun τ => by
        simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul, p0, p1, p2]; simp
      have a := along dr (ee 1)
      rw [e] at a
      rw [a.unique b, (slice_deriv F.smooth₁ (s₁ + σ) (z 0)).deriv, add_zero]
    have e2 : fderiv ℝ r p (ee 2) = -deriv (Δ (s₁ + σ)) (z 1) := by
      have b := ((slice_deriv F.smooth₂ (s₁ + σ) (z 1 + 0)).comp_const_add (z 1) 0).const_sub (Γ (s₁ + σ) (z 0))
      have e : (fun τ : ℝ => r (p + τ • ee 2)) = fun τ => Γ (s₁ + σ) (z 0) - Δ (s₁ + σ) (z 1 + τ) := funext fun τ => by
        simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul, p0, p1, p2]; simp
      have a := along dr (ee 2)
      rw [e] at a
      rw [a.unique b, (slice_deriv F.smooth₂ (s₁ + σ) (z 1)).deriv, add_zero]
    rw [flux, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, e1, e2, show r p = Γ (s₁ + σ) (z 0) - Δ (s₁ + σ) (z 1) from rfl, W, W, ← neg_div]
    congr 1
    simp only [det3, Pi.neg_apply]; ring
  simp only [fl, integral_neg, neg_inj, add_zero, add_sub_cancel] at D
  have c : ∀ s ∈ Icc s₁ s₂, ∫ x in Icc (0 : Fin 2 → ℝ) (fun _ => 2 * Real.pi), W (Γ s (x 0) - Δ s (x 1)) (deriv (Γ s) (x 0)) (deriv (Δ s) (x 1)) =
      ∫ t in (0 : ℝ)..2 * Real.pi, ∫ u in (0 : ℝ)..2 * Real.pi, W (Γ s t - Δ s u) (deriv (Γ s) t) (deriv (Δ s) u) := fun s hs =>
    square_iter (g := fun t u => W (Γ s t - Δ s u) (deriv (Γ s) t) (deriv (Δ s) u)) (F.pair (h s hs)).element_cont
  rw [c s₂ ⟨h12, le_rfl⟩, c s₁ ⟨le_rfl, h12⟩] at D
  rw [gaussLink, gaussLink, D]

/-! ## 2. The crossing -/

/-- During `|s| ≤ S` the curves touch once, at `s = 0`, in the point with the parameters `t₀` and `u₀`. -/
structure Crossing (Γ Δ : ℝ → ℝ → V3) (S t₀ u₀ : ℝ) : Prop extends Family Γ Δ where
  pos : 0 < S
  apart : ∀ s, |s| ≤ S → s ≠ 0 → ∀ t u, Γ s t ≠ Δ s u
  meet : Γ 0 t₀ = Δ 0 u₀
  once : ∀ x y, |x| ≤ Real.pi → |y| ≤ Real.pi → Γ 0 (t₀ + x) = Δ 0 (u₀ + y) → x = 0 ∧ y = 0

/-- `c · (a × b)`: the speed of the first curve against the second at the crossing, and the two directions. -/
def speed (Γ Δ : ℝ → ℝ → V3) (t₀ u₀ : ℝ) : ℝ := det3 (deriv (fun s => Γ s t₀ - Δ s u₀) 0) (deriv (Γ 0) t₀) (deriv (Δ 0) u₀)

/-- A bound that can be integrated over the square. -/
theorem root_int : IntegrableOn (fun z : ℝ × ℝ => |z.1| ^ (-(1 / 2) : ℝ) * |z.2| ^ (-(1 / 2) : ℝ)) (Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi) (volume.prod volume) := by
  have hπ := Real.pi_pos
  have p : IntervalIntegrable (fun x : ℝ => |x| ^ (-(1 / 2) : ℝ)) volume 0 Real.pi := by
    refine (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2)) (by norm_num) (a := 0) (b := Real.pi)).congr fun x hx => ?_
    rw [uIoc_of_le hπ.le] at hx
    rw [abs_of_pos hx.1]
  have n : IntervalIntegrable (fun x : ℝ => |x| ^ (-(1 / 2) : ℝ)) volume (-Real.pi) 0 := by
    have := p.comp_mul_left (c := -1)
    simp only [neg_mul, one_mul, abs_neg, div_neg, div_one, neg_zero] at this
    exact this.symm
  have h : IntegrableOn (fun x : ℝ => |x| ^ (-(1 / 2) : ℝ)) (Icc (-Real.pi) Real.pi) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact n.trans p
  rw [IntegrableOn, ← Measure.prod_restrict]
  exact h.mul_prod h

theorem inv_norm_le {p : ℝ × ℝ × ℝ} (h1 : p.2.1 ≠ 0) (h2 : p.2.2 ≠ 0) : 1 / ‖p‖ ≤ |p.2.1| ^ (-(1 / 2) : ℝ) * |p.2.2| ^ (-(1 / 2) : ℝ) := by
  have a1 := abs_pos.2 h1
  have a2 := abs_pos.2 h2
  have k1 : |p.2.1| ≤ ‖p‖ := (norm_fst_le p.2).trans (norm_snd_le p)
  have k2 : |p.2.2| ≤ ‖p‖ := (norm_snd_le p.2).trans (norm_snd_le p)
  have hp : 0 < ‖p‖ := lt_of_lt_of_le a1 k1
  have r : ∀ {x : ℝ}, 0 < x → x ^ (-(1 / 2) : ℝ) = 1 / √x := fun hx => by rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, one_div]
  rw [r a1, r a2, div_mul_div_comm, one_mul, ← Real.sqrt_mul a1.le]
  refine one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) ?_
  refine Real.sqrt_le_iff.2 ⟨hp.le, ?_⟩
  nlinarith

/-- An integral over a period, from the crossing. -/
theorem shift {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) (t₀ : ℝ) : ∫ t in (0 : ℝ)..2 * Real.pi, f t = ∫ x in (-Real.pi)..Real.pi, f (t₀ + x) := by
  rw [intervalIntegral.integral_comp_add_left f t₀]
  have := hf.intervalIntegral_add_eq (t₀ + -Real.pi) 0
  rw [zero_add] at this
  rw [← this]; congr 1; ring

theorem deriv_periodic {f : ℝ → V3} (h : ∀ t, f (t + 2 * Real.pi) = f t) (t : ℝ) : deriv f (t + 2 * Real.pi) = deriv f t := by
  rw [← deriv_comp_add_const f (2 * Real.pi) t]; congr 1; exact funext h

namespace Crossing

variable {Γ Δ : ℝ → ℝ → V3} {S t₀ u₀ : ℝ} (H : Crossing Γ Δ S t₀ u₀)

/-- The three vectors of Gauss's element, from the crossing. -/
def R (Γ Δ : ℝ → ℝ → V3) (t₀ u₀ : ℝ) (p : ℝ × ℝ × ℝ) : V3 := Γ p.1 (t₀ + p.2.1) - Δ p.1 (u₀ + p.2.2)
/-- The first direction. -/
def X (Γ : ℝ → ℝ → V3) (t₀ : ℝ) (p : ℝ × ℝ × ℝ) : V3 := deriv (Γ p.1) (t₀ + p.2.1)
/-- The second. -/
def Y (Δ : ℝ → ℝ → V3) (u₀ : ℝ) (p : ℝ × ℝ × ℝ) : V3 := deriv (Δ p.1) (u₀ + p.2.2)

include H

theorem R_smooth : ContDiff ℝ 2 (R Γ Δ t₀ u₀) :=
  (H.smooth₁.comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_fst.comp contDiff_snd)))).sub (H.smooth₂.comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.comp contDiff_snd))))
theorem X_smooth : ContDiff ℝ 1 (X Γ t₀) := (slice_smooth H.smooth₁).comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_fst.comp contDiff_snd)))
theorem Y_smooth : ContDiff ℝ 1 (Y Δ u₀) := (slice_smooth H.smooth₂).comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.comp contDiff_snd)))

/-- The linear part is two straight wires. -/
theorem R_linear (p : ℝ × ℝ × ℝ) : fderiv ℝ (R Γ Δ t₀ u₀) 0 p = linP (deriv (fun s => Γ s t₀ - Δ s u₀) 0) (deriv (Γ 0) t₀) (deriv (Δ 0) u₀) p := by
  have d := (H.R_smooth.differentiable (by norm_num)) 0
  have k1 : fderiv ℝ (R Γ Δ t₀ u₀) 0 (1, 0, 0) = deriv (fun s => Γ s t₀ - Δ s u₀) 0 := by
    have a := (along' d (1, 0, 0)).deriv
    rw [← a]; congr 1; funext τ; simp [R]
  have k2 : fderiv ℝ (R Γ Δ t₀ u₀) 0 (0, 1, 0) = deriv (Γ 0) t₀ := by
    have a := along' d (0, 1, 0)
    have b := ((slice_deriv H.smooth₁ 0 (t₀ + 0)).comp_const_add t₀ 0).sub_const (Δ 0 u₀)
    have e : (fun τ : ℝ => R Γ Δ t₀ u₀ (0 + τ • (0, 1, 0))) = fun τ => Γ 0 (t₀ + τ) - Δ 0 u₀ := funext fun τ => by simp [R]
    rw [e] at a
    rw [a.unique b, add_zero, (slice_deriv H.smooth₁ 0 t₀).deriv]
  have k3 : fderiv ℝ (R Γ Δ t₀ u₀) 0 (0, 0, 1) = -deriv (Δ 0) u₀ := by
    have a := along' d (0, 0, 1)
    have b := ((slice_deriv H.smooth₂ 0 (u₀ + 0)).comp_const_add u₀ 0).const_sub (Γ 0 t₀)
    have e : (fun τ : ℝ => R Γ Δ t₀ u₀ (0 + τ • (0, 0, 1))) = fun τ => Γ 0 t₀ - Δ 0 (u₀ + τ) := funext fun τ => by simp [R]
    rw [e] at a
    rw [a.unique b, add_zero, (slice_deriv H.smooth₂ 0 u₀).deriv]
  have e : p = p.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + p.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + p.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_add, map_smul, map_smul, map_smul, k1, k2, k3]
  funext i
  simp only [linP, lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]; ring

theorem R_ne {p : ℝ × ℝ × ℝ} (h0 : p ≠ 0) (h1 : |p.1| ≤ S) (h2 : |p.2.1| ≤ Real.pi) (h3 : |p.2.2| ≤ Real.pi) : R Γ Δ t₀ u₀ p ≠ 0 := fun h => by
  have e : Γ p.1 (t₀ + p.2.1) = Δ p.1 (u₀ + p.2.2) := sub_eq_zero.1 h
  by_cases hs : p.1 = 0
  · rw [hs] at e
    obtain ⟨a, b⟩ := H.once _ _ h2 h3 e
    exact h0 (Prod.ext hs (Prod.ext a b))
  · exact H.apart _ h1 hs _ _ e

/-- The difference of the elements of the curves and of the straight wires. -/
def rest (Γ Δ : ℝ → ℝ → V3) (t₀ u₀ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  W (R Γ Δ t₀ u₀ p) (X Γ t₀ p) (Y Δ u₀ p) - W (linP (deriv (fun s => Γ s t₀ - Δ s u₀) 0) (deriv (Γ 0) t₀) (deriv (Δ 0) u₀) p) (deriv (Γ 0) t₀) (deriv (Δ 0) u₀)

omit H in
theorem W_contAt {A : Type*} [TopologicalSpace A] {r v w : A → V3} {p : A} (hr : ContinuousAt r p) (hv : ContinuousAt v p) (hw : ContinuousAt w p) (h : r p ≠ 0) : ContinuousAt (fun t => W (r t) (v t) (w t)) p :=
  (det3_cont.continuousAt.comp (hr.prodMk (hv.prodMk hw))).div ((len_cont.continuousAt.comp hr).pow 3) (pow_pos (Real.sqrt_pos.2 (nsq_pos h)) 3).ne'

omit H in
theorem lin_ne0 (hD : speed Γ Δ t₀ u₀ ≠ 0) {p : ℝ × ℝ × ℝ} (h0 : p ≠ 0) : linP (deriv (fun s => Γ s t₀ - Δ s u₀) 0) (deriv (Γ 0) t₀) (deriv (Δ 0) u₀) p ≠ 0 := fun h => by
  obtain ⟨m, hm, hl⟩ := lin_lower hD
  have := hl p
  rw [h, norm_zero] at this
  have : 0 < m * ‖p‖ := mul_pos hm (norm_pos_iff.2 h0)
  linarith

theorem rest_cont (hD : speed Γ Δ t₀ u₀ ≠ 0) {p : ℝ × ℝ × ℝ} (h0 : p ≠ 0) (h1 : |p.1| ≤ S) (h2 : |p.2.1| ≤ Real.pi) (h3 : |p.2.2| ≤ Real.pi) : ContinuousAt (rest Γ Δ t₀ u₀) p :=
  (W_contAt H.R_smooth.continuous.continuousAt H.X_smooth.continuous.continuousAt H.Y_smooth.continuous.continuousAt (H.R_ne h0 h1 h2 h3)).sub
    (W_contAt (lin_cont _ _ _).continuousAt continuousAt_const continuousAt_const (lin_ne0 hD h0))

/-- **The rest is at most a constant over the distance from the crossing.** -/
theorem rest_bound (hD : speed Γ Δ t₀ u₀ ≠ 0) : ∃ C : ℝ, ∀ p : ℝ × ℝ × ℝ, p ≠ 0 → |p.1| ≤ S → |p.2.1| ≤ Real.pi → |p.2.2| ≤ Real.pi → |rest Γ Δ t₀ u₀ p| ≤ C * (1 / ‖p‖) := by
  obtain ⟨C, hC, η, hη, hn⟩ := near (R := R Γ Δ t₀ u₀) (X := X Γ t₀) (Y := Y Δ u₀) H.R_smooth.contDiffAt H.X_smooth.contDiffAt H.Y_smooth.contDiffAt (by simp [R, H.meet]) H.R_linear (by simp [X]) (by simp [Y]) hD
  let T : Set (ℝ × ℝ × ℝ) := (Icc (-S) S ×ˢ Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi) ∩ {p | η ≤ ‖p‖}
  have hT : IsCompact T := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right (isClosed_le continuous_const continuous_norm)
  have cT : ContinuousOn (rest Γ Δ t₀ u₀) T := fun p hp => (H.rest_cont hD (norm_pos_iff.1 (lt_of_lt_of_le hη hp.2)) (abs_le.2 hp.1.1) (abs_le.2 hp.1.2.1) (abs_le.2 hp.1.2.2)).continuousWithinAt
  obtain ⟨B, hB⟩ := hT.exists_bound_of_continuousOn cT
  refine ⟨C + |B| * (S + Real.pi), fun p h0 h1 h2 h3 => ?_⟩
  have hp := norm_pos_iff.2 h0
  have hπ := Real.pi_pos
  have hS := H.pos
  have top : ‖p‖ ≤ S + Real.pi := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [Real.norm_eq_abs]; linarith
    · rw [Real.norm_eq_abs]; linarith
    · rw [Real.norm_eq_abs]; linarith
  rcases le_total ‖p‖ η with h | h
  · refine (hn p h0 h).trans ?_
    rw [div_eq_mul_one_div]
    gcongr
    have : 0 ≤ |B| * (S + Real.pi) := by positivity
    linarith
  · have k := hB p ⟨⟨abs_le.1 h1, abs_le.1 h2, abs_le.1 h3⟩, h⟩
    rw [Real.norm_eq_abs] at k
    refine k.trans ((le_abs_self B).trans ?_)
    have : |B| ≤ |B| * (S + Real.pi) * (1 / ‖p‖) := by
      rw [mul_one_div, le_div_iff₀ hp]; gcongr
    refine this.trans ?_
    gcongr
    linarith

/-- The square round the crossing. -/
abbrev sq : Set (ℝ × ℝ) := Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi

/-- **The rest goes continuously through the crossing.** -/
theorem rest_limit (hD : speed Γ Δ t₀ u₀ ≠ 0) : Tendsto (fun s => ∫ z in sq, rest Γ Δ t₀ u₀ (s, z) ∂(volume.prod volume)) (𝓝[≠] 0) (𝓝 (∫ z in sq, rest Γ Δ t₀ u₀ (0, z) ∂(volume.prod volume))) := by
  obtain ⟨C, hC⟩ := H.rest_bound hD
  have hS := H.pos
  have near0 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), |s| ≤ S ∧ s ≠ 0 := by
    have : ∀ᶠ s in 𝓝[≠] (0 : ℝ), |s| ≤ S := nhdsWithin_le_nhds (by filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hS] with s hs; rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs; exact hs.le)
    filter_upwards [this, self_mem_nhdsWithin] with s h1 h2 using ⟨h1, h2⟩
  have off : ∀ᵐ z : ℝ × ℝ ∂((volume.prod volume).restrict sq), z.1 ≠ 0 ∧ z.2 ≠ 0 := by
    refine ae_restrict_of_ae ?_
    have h : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
    exact (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
  have inside : ∀ᵐ z : ℝ × ℝ ∂((volume.prod volume).restrict sq), |z.1| ≤ Real.pi ∧ |z.2| ≤ Real.pi := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with z hz using ⟨abs_le.2 hz.1, abs_le.2 hz.2⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun z => C * (|z.1| ^ (-(1 / 2) : ℝ) * |z.2| ^ (-(1 / 2) : ℝ))) ?_ ?_ (root_int.const_mul C) ?_
  · filter_upwards [near0] with s hs
    refine ContinuousOn.aestronglyMeasurable (fun z hz => ?_) (measurableSet_Icc.prod measurableSet_Icc)
    exact (ContinuousAt.comp (f := fun z : ℝ × ℝ => (s, z)) (H.rest_cont hD (fun h => hs.2 (congrArg Prod.fst h)) hs.1 (abs_le.2 hz.1) (abs_le.2 hz.2)) (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  · filter_upwards [near0] with s hs
    filter_upwards [off, inside] with z h1 h2
    rw [Real.norm_eq_abs]
    have k := hC (s, z) (fun h => hs.2 (congrArg Prod.fst h)) hs.1 h2.1 h2.2
    have hC0 : 0 ≤ C := by
      have p0 : 0 < 1 / ‖(s, z)‖ := one_div_pos.2 (norm_pos_iff.2 fun h => hs.2 (congrArg Prod.fst h))
      exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans k) p0
    exact k.trans (mul_le_mul_of_nonneg_left (inv_norm_le (p := (s, z)) h1.1 h1.2) hC0)
  · filter_upwards [off, inside] with z h1 h2
    have c := H.rest_cont hD (p := (0, z)) (fun h => h1.1 (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h)) (by simpa using hS.le) h2.1 h2.2
    exact (ContinuousAt.comp (f := fun s : ℝ => (s, z)) c (continuous_id.prodMk continuous_const).continuousAt).tendsto.mono_left nhdsWithin_le_nhds

omit H in
theorem sq_iter {g : ℝ × ℝ → ℝ} (hg : Continuous g) : ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi, g (x, y) = ∫ z in sq, g z ∂(volume.prod volume) := by
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [setIntegral_prod _ (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)), intervalIntegral.integral_of_le hπ, integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  rw [intervalIntegral.integral_of_le hπ, integral_Icc_eq_integral_Ioc]

/-- **The linking number is two straight wires and a rest.** -/
theorem value (hD : speed Γ Δ t₀ u₀ ≠ 0) {s : ℝ} (h1 : |s| ≤ S) (h2 : s ≠ 0) :
    4 * Real.pi * gaussLink (Γ s) (Δ s) = wires (deriv (fun s => Γ s t₀ - Δ s u₀) 0) (deriv (Γ 0) t₀) (deriv (Δ 0) u₀) Real.pi s + ∫ z in sq, rest Γ Δ t₀ u₀ (s, z) ∂(volume.prod volume) := by
  have P := H.toFamily.pair (H.apart s h1 h2)
  have hπ := Real.pi_pos
  let g : ℝ × ℝ → ℝ := fun z => W (R Γ Δ t₀ u₀ (s, z)) (X Γ t₀ (s, z)) (Y Δ u₀ (s, z))
  let l : ℝ × ℝ → ℝ := fun z => W (linP (deriv (fun s => Γ s t₀ - Δ s u₀) 0) (deriv (Γ 0) t₀) (deriv (Δ 0) u₀) (s, z)) (deriv (Γ 0) t₀) (deriv (Δ 0) u₀)
  have cs : Continuous fun z : ℝ × ℝ => (s, z) := continuous_const.prodMk continuous_id
  have hg : Continuous g := W_cont (H.R_smooth.continuous.comp cs) (H.X_smooth.continuous.comp cs) (H.Y_smooth.continuous.comp cs) fun z => sub_ne_zero.2 (H.apart s h1 h2 _ _)
  have hl : Continuous l := W_cont ((lin_cont _ _ _).comp cs) continuous_const continuous_const fun z => lin_ne hD h2 _ _
  have e1 : 4 * Real.pi * gaussLink (Γ s) (Δ s) = ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi, g (x, y) := by
    rw [gaussLink, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have p1 : Function.Periodic (fun t => ∫ u in (0 : ℝ)..2 * Real.pi, W (Γ s t - Δ s u) (deriv (Γ s) t) (deriv (Δ s) u)) (2 * Real.pi) := fun t => by simp only [H.closed₁ s, deriv_periodic (H.closed₁ s)]
    rw [shift p1 t₀]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have p2 : Function.Periodic (fun u => W (Γ s (t₀ + x) - Δ s u) (deriv (Γ s) (t₀ + x)) (deriv (Δ s) u)) (2 * Real.pi) := fun u => by simp only [H.closed₂ s, deriv_periodic (H.closed₂ s)]
    exact shift p2 u₀
  have e2 : wires (deriv (fun s => Γ s t₀ - Δ s u₀) 0) (deriv (Γ 0) t₀) (deriv (Δ 0) u₀) Real.pi s = ∫ z in sq, l z ∂(volume.prod volume) := sq_iter hl
  have i := fun {f : ℝ × ℝ → ℝ} (hf : Continuous f) => hf.continuousOn.integrableOn_compact (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc : IsCompact sq)
  have ir : IntegrableOn (fun z => rest Γ Δ t₀ u₀ (s, z)) sq (volume.prod volume) := i (hg.sub hl)
  rw [e1, sq_iter hg, e2]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) (integral_add (i hl) ir)
  simp only [rest, g, l]; ring

/-- **When two closed curves pass through each other the linking number changes by one**: after the crossing minus before it is the sign of `c · (a × b)`. -/
theorem jump (hD : speed Γ Δ t₀ u₀ ≠ 0) {s s' : ℝ} (hs : 0 < s) (hs1 : s ≤ S) (hs' : s' < 0) (hs2 : -S ≤ s') : gaussLink (Γ s) (Δ s) - gaussLink (Γ s') (Δ s') = sgn (speed Γ Δ t₀ u₀) := by
  have hπ := Real.pi_pos
  have hS := H.pos
  obtain ⟨w1, w2⟩ := two_wires (T := Real.pi) hD hπ
  have rl := H.rest_limit hD
  have r1 := rl.mono_left (nhdsWithin_mono (0 : ℝ) (fun x (hx : 0 < x) => (ne_of_gt hx : x ≠ 0)) : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0)
  have r2 := rl.mono_left (nhdsWithin_mono (0 : ℝ) (fun x (hx : x < 0) => (ne_of_lt hx : x ≠ 0)) : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0)
  have c1 : ∀ᶠ σ in 𝓝[>] (0 : ℝ), 4 * Real.pi * gaussLink (Γ s) (Δ s) = wires (deriv (fun s => Γ s t₀ - Δ s u₀) 0) (deriv (Γ 0) t₀) (deriv (Δ 0) u₀) Real.pi σ + ∫ z in sq, rest Γ Δ t₀ u₀ (σ, z) ∂(volume.prod volume) := by
    filter_upwards [Ioc_mem_nhdsGT hs] with σ hσ
    have b : |σ| ≤ S := by rw [abs_of_pos hσ.1]; exact hσ.2.trans hs1
    rw [← H.value hD b hσ.1.ne', link_const H.toFamily hσ.2 fun x hx t u => H.apart x (by rw [abs_of_pos (hσ.1.trans_le hx.1)]; exact hx.2.trans hs1) (hσ.1.trans_le hx.1).ne' t u]
  have c2 : ∀ᶠ σ in 𝓝[<] (0 : ℝ), 4 * Real.pi * gaussLink (Γ s') (Δ s') = wires (deriv (fun s => Γ s t₀ - Δ s u₀) 0) (deriv (Γ 0) t₀) (deriv (Δ 0) u₀) Real.pi σ + ∫ z in sq, rest Γ Δ t₀ u₀ (σ, z) ∂(volume.prod volume) := by
    filter_upwards [Ico_mem_nhdsLT hs'] with σ hσ
    have b : |σ| ≤ S := by rw [abs_of_neg hσ.2]; linarith [hσ.1]
    rw [← H.value hD b hσ.2.ne, link_const H.toFamily hσ.1 fun x hx t u => H.apart x (by rw [abs_of_neg (hx.2.trans_lt hσ.2)]; linarith [hx.1]) (hx.2.trans_lt hσ.2).ne t u]
  have l1 := tendsto_nhds_unique (tendsto_const_nhds.congr' c1) (w1.add r1)
  have l2 := tendsto_nhds_unique (tendsto_const_nhds.congr' c2) (w2.add r2)
  have e : 4 * Real.pi * (gaussLink (Γ s) (Δ s) - gaussLink (Γ s') (Δ s')) = 4 * Real.pi * sgn (speed Γ Δ t₀ u₀) := by
    rw [mul_sub, l1, l2]; simp only [speed]; ring
  exact mul_left_cancel₀ (by positivity) e

/-- **The jump is exactly one.** -/
theorem jump_one (hD : speed Γ Δ t₀ u₀ ≠ 0) {s s' : ℝ} (hs : 0 < s) (hs1 : s ≤ S) (hs' : s' < 0) (hs2 : -S ≤ s') : |gaussLink (Γ s) (Δ s) - gaussLink (Γ s') (Δ s')| = 1 := by
  rw [H.jump hD hs hs1 hs' hs2, sgn]; split <;> norm_num

end Crossing

end RH.HopfLink
