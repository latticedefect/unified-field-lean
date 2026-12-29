import Vendor.Whole.Dec28.HopfLink.Straight
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Any two circles of Hopf's fibration are linked exactly once

Tom, 2026-12-28: "Prove the Hopf circles are linked once".

* **`family`**: when a circle moves through the fibration without touching the other one, and reaches the point that goes to infinity only at the end, Gauss's integral at the beginning is the integral at the
  end. Before the end this is `deform`; at the end the integrals converge, because their element is bounded (`G_le`).
* **`hopf_gauss`**: for every `M` with `Mᵀ = −M`, `M² = −1`, and any two different circles of its fibration that do not pass through the point at infinity, Gauss's linking integral of the two curves in space is `pf M`,
  the hand of the fibration: `1` or `−1`. So they are linked exactly once.
* `hopf_linked_once`: its absolute value is one.

The proof moves the first circle until it runs through infinity and is a straight line; there the integral is `line_integral`, `2 pf M` for each point of the second circle.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HopfLink

open Matrix Set MeasureTheory Filter Topology

variable {M : Matrix (Fin 4) (Fin 4) ℝ}

/-! ## 1. Smoothness -/

theorem st_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : E → Fin 4 → ℝ} {p : E} {n : WithTop ℕ∞} (hX : ContDiffAt ℝ n X p) (h : X p 3 ≠ 1) : ContDiffAt ℝ n (fun p => st (X p)) p := by
  have c := contDiffAt_pi.1 hX
  have h1 : 1 - X p 3 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have d : ContDiffAt ℝ n (fun p => 1 - X p 3) p := contDiffAt_const.sub (c 3)
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact (c 0).div d h1
  · exact (c 1).div d h1
  · exact (c 2).div d h1

theorem st_deriv {X : ℝ → Fin 4 → ℝ} {X' : Fin 4 → ℝ} {t : ℝ} (hX : HasDerivAt X X' t) (h : X t 3 ≠ 1) : HasDerivAt (fun t => st (X t)) (dst (X t) X') t := by
  have c := hasDerivAt_pi.1 hX
  have h1 : 1 - X t 3 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have d := (c 3).const_sub 1
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact ((c 0).div d h1).congr_deriv (show _ = X' 0 / (1 - X t 3) + X t 0 * X' 3 / (1 - X t 3) ^ 2 by field_simp; ring)
  · exact ((c 1).div d h1).congr_deriv (show _ = X' 1 / (1 - X t 3) + X t 1 * X' 3 / (1 - X t 3) ^ 2 by field_simp; ring)
  · exact ((c 2).div d h1).congr_deriv (show _ = X' 2 / (1 - X t 3) + X t 2 * X' 3 / (1 - X t 3) ^ 2 by field_simp; ring)

theorem mulVec_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n fun v : Fin 4 → ℝ => M *ᵥ v :=
  (LinearMap.toContinuousLinearMap (Matrix.toLin' M)).contDiff

theorem hline_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E → Fin 4 → ℝ} {θ : E → ℝ} {p : E} {n : WithTop ℕ∞} (hx : ContDiffAt ℝ n x p) (hθ : ContDiffAt ℝ n θ p) :
    ContDiffAt ℝ n (fun p => hline M (x p) (θ p)) p :=
  ((Real.contDiff_cos.contDiffAt.comp p hθ).smul hx).add ((Real.contDiff_sin.contDiffAt.comp p hθ).smul (mulVec_contDiff.contDiffAt.comp p hx))

theorem mulVec_cont : Continuous fun v : Fin 4 → ℝ => M *ᵥ v := (mulVec_contDiff (n := 0)).continuous

theorem hline_contAt {A : Type*} [TopologicalSpace A] {x : A → Fin 4 → ℝ} {θ : A → ℝ} {p : A} (hx : ContinuousAt x p) (hθ : ContinuousAt θ p) : ContinuousAt (fun p => hline M (x p) (θ p)) p :=
  ((Real.continuous_cos.continuousAt.comp hθ).smul hx).add ((Real.continuous_sin.continuousAt.comp hθ).smul (mulVec_cont.continuousAt.comp hx))

/-- The element is continuous away from infinity. -/
theorem K_cont {A : Type*} [TopologicalSpace A] {X Y : A → Fin 4 → ℝ} {a : A} (hX : ContinuousAt X a) (hY : ContinuousAt Y a) (h1 : X a 3 ≠ 1) (h2 : Y a 3 ≠ 1) (h3 : st (X a) - st (Y a) ≠ 0) :
    ContinuousAt (fun a => K M (X a) (Y a)) a := by
  have st' : ∀ {Z : A → Fin 4 → ℝ}, ContinuousAt Z a → Z a 3 ≠ 1 → ∀ i, ContinuousAt (fun a => st (Z a) i) a := fun {Z} hZ h i => by
    have c := fun i => (continuousAt_pi.1 hZ i)
    have h1 : 1 - Z a 3 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    fin_cases i
    · exact (c 0).div (continuousAt_const.sub (c 3)) h1
    · exact (c 1).div (continuousAt_const.sub (c 3)) h1
    · exact (c 2).div (continuousAt_const.sub (c 3)) h1
  have dst' : ∀ {Z : A → Fin 4 → ℝ}, ContinuousAt Z a → Z a 3 ≠ 1 → ∀ i, ContinuousAt (fun a => dst (Z a) (M *ᵥ Z a) i) a := fun {Z} hZ h i => by
    have c := fun i => (continuousAt_pi.1 hZ i)
    have m := fun i => (continuousAt_pi.1 (mulVec_cont.continuousAt.comp hZ : ContinuousAt (fun a => M *ᵥ Z a) a) i)
    have h1 : 1 - Z a 3 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have d : ContinuousAt (fun a => 1 - Z a 3) a := continuousAt_const.sub (c 3)
    have k : ∀ i, ContinuousAt (fun a => (M *ᵥ Z a) i / (1 - Z a 3) + Z a i * (M *ᵥ Z a) 3 / (1 - Z a 3) ^ 2) a := fun i => ((m i).div d h1).add (((c i).mul (m 3)).div (d.pow 2) (pow_ne_zero 2 h1))
    fin_cases i
    · exact k 0
    · exact k 1
    · exact k 2
  have s := fun i => (st' hX h1 i).sub (st' hY h2 i)
  have u := dst' hX h1
  have v := dst' hY h2
  have hn := nsq_pos h3
  have nn : ContinuousAt (fun a => nsq (st (X a) - st (Y a))) a := (((s 0).pow 2).add ((s 1).pow 2)).add ((s 2).pow 2)
  have dd : ContinuousAt (fun a => det3 (st (X a) - st (Y a)) (dst (X a) (M *ᵥ X a)) (dst (Y a) (M *ᵥ Y a))) a :=
    (((s 0).mul (((u 1).mul (v 2)).sub ((u 2).mul (v 1)))).sub ((s 1).mul (((u 0).mul (v 2)).sub ((u 2).mul (v 0))))).add ((s 2).mul (((u 0).mul (v 1)).sub ((u 1).mul (v 0))))
  exact dd.div ((Real.continuous_sqrt.continuousAt.comp nn).pow 3) (pow_pos (Real.sqrt_pos.2 hn) 3).ne'

/-- And measurable everywhere. -/
theorem K_meas {A : Type*} [MeasurableSpace A] {X Y : A → Fin 4 → ℝ} (hX : Measurable X) (hY : Measurable Y) : Measurable fun a => K M (X a) (Y a) := by
  have cX := fun i => measurable_pi_iff.1 hX i
  have cY := fun i => measurable_pi_iff.1 hY i
  have mX := fun i => measurable_pi_iff.1 ((mulVec_cont (M := M)).measurable.comp hX) i
  have mY := fun i => measurable_pi_iff.1 ((mulVec_cont (M := M)).measurable.comp hY) i
  simp only [Function.comp] at mX mY
  simp only [K, W, det3, nsq, st, dst, Pi.sub_apply, cons_val_zero, cons_val_one, cons_val]
  fun_prop

/-! ## 2. The family -/

/-- The square of two periods. -/
abbrev Q : Set (Fin 2 → ℝ) := Icc 0 fun _ => 2 * Real.pi

/-- Gauss's integral of two circles, over the square. -/
def J (M : Matrix (Fin 4) (Fin 4) ℝ) (x y : Fin 4 → ℝ) : ℝ := ∫ z in Q, K M (hline M x (z 0)) (hline M y (z 1))

section
variable (hM : IsHopf M)
include hM

theorem hline_perp {x : Fin 4 → ℝ} (t : ℝ) : hline M x t ⬝ᵥ (M *ᵥ hline M x t) = 0 := hM.self _

theorem hline_dunit {x : Fin 4 → ℝ} (hx : x ⬝ᵥ x = 1) (t : ℝ) : (M *ᵥ hline M x t) ⬝ᵥ (M *ᵥ hline M x t) = 1 := by rw [hM.iso, hline_unit hM hx]

omit hM in
theorem st_ne {X Y : Fin 4 → ℝ} (hX : X ⬝ᵥ X = 1) (hY : Y ⬝ᵥ Y = 1) (h1 : X 3 ≠ 1) (h2 : Y 3 ≠ 1) (h : X ≠ Y) : st X - st Y ≠ 0 := fun h0 => by
  have e := nsq_st_sub hX hY h1 h2
  have := lt_one hX h1; have := lt_one hY h2; have := d4_pos h
  rw [h0, show nsq 0 = 0 by simp [nsq]] at e
  have : 0 < d4 X Y / ((1 - X 3) * (1 - Y 3)) := by positivity
  linarith

theorem K_le {X Y : Fin 4 → ℝ} (hX : X ⬝ᵥ X = 1) (hY : Y ⬝ᵥ Y = 1) (h : X ≠ Y) : |K M X Y| ≤ 1 / d4 X Y :=
  G_le hX hY (by rw [hM.iso, hX]) (by rw [hM.iso, hY]) (hM.self X) (hM.self Y) h

omit hM in
theorem ae_first {P : ℝ → Prop} (h : ∀ᵐ t : ℝ, P t) : ∀ᵐ z : Fin 2 → ℝ, P (z 0) := (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => (volume : Measure ℝ)) 0).ae h

/-- A circle runs through infinity at isolated times only. -/
theorem pole_times {x : Fin 4 → ℝ} (hx : x ⬝ᵥ x = 1) : ∀ᵐ t : ℝ, hline M x t 3 ≠ 1 := by
  have cnt : {t : ℝ | hline M x t 3 = 1}.Countable := by
    by_cases hne : ∃ t₀, hline M x t₀ 3 = 1
    · obtain ⟨t₀, h0⟩ := hne
      have e0 := eq_pole (hline_unit hM hx t₀) h0
      refine (countable_range fun n : ℤ => t₀ + n * (2 * Real.pi)).mono fun t ht => ?_
      have e1 : hline M x t = hline M pole (t - t₀) := by rw [← e0, hline_add hM]; congr 1; ring
      have e2 : Real.cos (t - t₀) = 1 := by rw [← (line_pt hM (t - t₀)).2.2.2, ← e1]; exact ht
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 e2
      exact ⟨n, by show t₀ + n * (2 * Real.pi) = t; rw [hn]; ring⟩
    · rw [show {t : ℝ | hline M x t 3 = 1} = ∅ from eq_empty_of_forall_notMem fun t ht => hne ⟨t, ht⟩]
      exact countable_empty
  exact measure_eq_zero_iff_ae_notMem.1 (cnt.measure_zero volume)

instance : IsFiniteMeasure ((volume : Measure (Fin 2 → ℝ)).restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩

/-- Before the end nothing changes. -/
theorem family_before {ξ : ℝ → Fin 4 → ℝ} {y : Fin 4 → ℝ} (hξ : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 ξ s) (hu : ∀ s ∈ Icc (0 : ℝ) 1, ξ s ⬝ᵥ ξ s = 1) (hy : y ⬝ᵥ y = 1)
    (hp : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t, hline M (ξ s) t ≠ pole) (hq : ∀ t, hline M y t ≠ pole) (hs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t u, hline M (ξ s) t ≠ hline M y u) : ∀ s ∈ Ico (0 : ℝ) 1, J M (ξ s) y = J M (ξ 0) y := by
  have hπ := Real.two_pi_pos
  have h3 : ∀ {v : Fin 4 → ℝ}, v ⬝ᵥ v = 1 → v ≠ pole → v 3 ≠ 1 := fun hv h h1 => h (eq_pole hv h1)
  have y3 : ∀ u, hline M y u 3 ≠ 1 := fun u => h3 (hline_unit hM hy u) (hq u)
  have x3 : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t, hline M (ξ s) t 3 ≠ 1 := fun s hs' t => h3 (hline_unit hM (hu s ⟨hs'.1, hs'.2.le⟩) t) (hp s hs' t)
  let r : (Fin 3 → ℝ) → V3 := fun p => st (hline M (ξ (p 0)) (p 1)) - st (hline M y (p 2))
  have pr : ∀ i : Fin 3, ∀ p : Fin 3 → ℝ, ContDiffAt ℝ 2 (fun p : Fin 3 → ℝ => p i) p := fun i p => (contDiff_apply ℝ ℝ i).contDiffAt
  have hr : ∀ p : Fin 3 → ℝ, p 0 ∈ Ico (0 : ℝ) 1 → ContDiffAt ℝ 2 r p ∧ r p ≠ 0 := fun p hp0 => by
    have h01 : p 0 ∈ Icc (0 : ℝ) 1 := ⟨hp0.1, hp0.2.le⟩
    refine ⟨(st_contDiffAt (hline_contDiffAt ((hξ _ h01).comp p (pr 0 p)) (pr 1 p)) (x3 _ hp0 _)).sub (st_contDiffAt (hline_contDiffAt contDiffAt_const (pr 2 p)) (y3 _)), ?_⟩
    exact st_ne (hline_unit hM (hu _ h01) _) (hline_unit hM hy _) (x3 _ hp0 _) (y3 _) (hs _ h01 _ _)
  have fl : ∀ s ∈ Ico (0 : ℝ) 1, ∀ z : Fin 2 → ℝ, flux r 0 (Fin.insertNth 0 s z) = -(K M (hline M (ξ s) (z 0)) (hline M y (z 1))) := fun s hs' z => by
    set p : Fin 3 → ℝ := Fin.insertNth 0 s z with hpd
    have p0 : p 0 = s := rfl
    have p1 : p 1 = z 0 := rfl
    have p2 : p 2 = z 1 := rfl
    obtain ⟨c, -⟩ := hr p (by rw [p0]; exact hs')
    have dr := c.differentiableAt (by norm_num)
    have e1 : fderiv ℝ r p (ee 1) = dst (hline M (ξ s) (z 0)) (M *ᵥ hline M (ξ s) (z 0)) := by
      have a := along dr (ee 1)
      have hl : HasDerivAt (fun τ : ℝ => hline M (ξ s) (z 0 + τ)) (M *ᵥ hline M (ξ s) (z 0)) 0 := by
        have := (hline_deriv hM (ξ s) (z 0 + 0)).comp_const_add (z 0) 0
        simpa using this
      have b := (st_deriv hl (by simpa using x3 s hs' (z 0))).sub_const (st (hline M y (z 1)))
      have e : (fun τ : ℝ => r (p + τ • ee 1)) = fun τ => st (hline M (ξ s) (z 0 + τ)) - st (hline M y (z 1)) := funext fun τ => by
        simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul, p0, p1, p2]; simp
      rw [e] at a
      simpa using a.unique b
    have e2 : fderiv ℝ r p (ee 2) = -dst (hline M y (z 1)) (M *ᵥ hline M y (z 1)) := by
      have a := along dr (ee 2)
      have hl : HasDerivAt (fun τ : ℝ => hline M y (z 1 + τ)) (M *ᵥ hline M y (z 1)) 0 := by
        have := (hline_deriv hM y (z 1 + 0)).comp_const_add (z 1) 0
        simpa using this
      have b := (st_deriv hl (by simpa using y3 (z 1))).const_sub (st (hline M (ξ s) (z 0)))
      have e : (fun τ : ℝ => r (p + τ • ee 2)) = fun τ => st (hline M (ξ s) (z 0)) - st (hline M y (z 1 + τ)) := funext fun τ => by
        simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul, p0, p1, p2]; simp
      rw [e] at a
      simpa using a.unique b
    have rp : r p = st (hline M (ξ s) (z 0)) - st (hline M y (z 1)) := by simp only [r, p0, p1, p2]
    rw [flux, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, e1, e2, rp, K, W, W, ← neg_div]
    congr 1
    simp only [det3, Pi.neg_apply]; ring
  intro s hs'
  have D := deform (r := r) hs'.1 (fun p h0 h1 => hr p ⟨h0, lt_of_le_of_lt h1 hs'.2⟩)
    (fun p => by simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; simp [hline_periodic]) (fun p => by simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; simp [hline_periodic])
  simp only [fl s hs', fl 0 ⟨le_rfl, one_pos⟩, integral_neg, neg_inj] at D
  exact D

omit hM in
/-- The circles stay apart. -/
theorem family_apart {ξ : ℝ → Fin 4 → ℝ} {y : Fin 4 → ℝ} (hξ : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 ξ s) (hs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t u, hline M (ξ s) t ≠ hline M y u) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Q, δ ≤ d4 (hline M (ξ s) (z 0)) (hline M y (z 1)) := by
  have hπ := Real.two_pi_pos
  have cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => d4 (hline M (ξ p.1) p.2.1) (hline M y p.2.2)) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) := fun p hp' => by
    have a : ContinuousAt (fun p : ℝ × ℝ × ℝ => hline M (ξ p.1) p.2.1) p :=
      hline_contAt (ContinuousAt.comp (f := fun p : ℝ × ℝ × ℝ => p.1) (hξ _ hp'.1).continuousAt continuous_fst.continuousAt) (continuous_fst.comp continuous_snd).continuousAt
    have b : ContinuousAt (fun p : ℝ × ℝ × ℝ => hline M y p.2.2) p := hline_contAt continuousAt_const (continuous_snd.comp continuous_snd).continuousAt
    have a' := continuousAt_pi.1 a
    have b' := continuousAt_pi.1 b
    exact ((((((a' 0).sub (b' 0)).pow 2).add (((a' 1).sub (b' 1)).pow 2)).add (((a' 2).sub (b' 2)).pow 2)).add (((a' 3).sub (b' 3)).pow 2)).continuousWithinAt
  obtain ⟨p₀, hp₀, hmin⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_isMinOn ⟨(0, 0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hπ.le⟩, ⟨le_rfl, hπ.le⟩⟩⟩ cont
  refine ⟨_, d4_pos (hs _ hp₀.1 p₀.2.1 p₀.2.2), fun s h01 z hz => ?_⟩
  have k := isMinOn_iff.1 hmin (s, z 0, z 1) ⟨h01, ⟨hz.1 0, hz.2 0⟩, ⟨hz.1 1, hz.2 1⟩⟩
  exact k

/-- At the end the integrals converge. -/
theorem family_limit {ξ : ℝ → Fin 4 → ℝ} {y : Fin 4 → ℝ} (hξ : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 ξ s) (hu : ∀ s ∈ Icc (0 : ℝ) 1, ξ s ⬝ᵥ ξ s = 1) (hy : y ⬝ᵥ y = 1)
    (hq : ∀ t, hline M y t ≠ pole) (hs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t u, hline M (ξ s) t ≠ hline M y u) : Tendsto (fun s => J M (ξ s) y) (𝓝[<] 1) (𝓝 (J M (ξ 1) y)) := by
  have y3 : ∀ u, hline M y u 3 ≠ 1 := fun u h1 => hq u (eq_pole (hline_unit hM hy u) h1)
  obtain ⟨δ, hδ0, hmin⟩ := family_apart hξ hs
  have ev : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT one_pos
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1 / δ) ?_ ?_ (integrable_const _) ?_
  · filter_upwards with s
    refine (K_meas ?_ ?_).aestronglyMeasurable
    · exact (((Real.continuous_cos.comp (continuous_apply 0)).smul continuous_const).add ((Real.continuous_sin.comp (continuous_apply 0)).smul continuous_const)).measurable
    · exact (((Real.continuous_cos.comp (continuous_apply 1)).smul continuous_const).add ((Real.continuous_sin.comp (continuous_apply 1)).smul continuous_const)).measurable
  · filter_upwards [ev] with s hs'
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    have h01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs'.1, hs'.2.le⟩
    exact (K_le hM (hline_unit hM (hu s h01) _) (hline_unit hM hy _) (hs s h01 _ _)).trans (one_div_le_one_div_of_le hδ0 (hmin s h01 z hz))
  · -- the times at which the last circle is at infinity do not count
    have one1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have ae2 := ae_first (pole_times hM (hu 1 one1))
    filter_upwards [ae_restrict_of_ae ae2] with z hz
    have c1 : ContinuousAt (fun s => hline M (ξ s) (z 0)) 1 := (hline_contDiffAt (M := M) (n := 0) ((hξ 1 one1).of_le (by norm_num)) contDiffAt_const).continuousAt
    exact (K_cont (M := M) c1 continuousAt_const hz (y3 _) (st_ne (hline_unit hM (hu 1 one1) _) (hline_unit hM hy _) hz (y3 _) (hs 1 one1 _ _))).tendsto.mono_left nhdsWithin_le_nhds

/-- **Gauss's integral at the beginning of the family is the integral at its end**, even when the circle runs through infinity there. -/
theorem family {ξ : ℝ → Fin 4 → ℝ} {y : Fin 4 → ℝ} (hξ : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 ξ s) (hu : ∀ s ∈ Icc (0 : ℝ) 1, ξ s ⬝ᵥ ξ s = 1) (hy : y ⬝ᵥ y = 1)
    (hp : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t, hline M (ξ s) t ≠ pole) (hq : ∀ t, hline M y t ≠ pole) (hs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t u, hline M (ξ s) t ≠ hline M y u) : J M (ξ 0) y = J M (ξ 1) y := by
  have const : Tendsto (fun s => J M (ξ s) y) (𝓝[<] 1) (𝓝 (J M (ξ 0) y)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ico_mem_nhdsLT one_pos] with s hs' using (family_before hM hξ hu hy hp hq hs s hs').symm
  exact tendsto_nhds_unique const (family_limit hM hξ hu hy hq hs)

/-! ## 3. The value -/

/-- The integral over the square, one variable after the other in either order. -/
theorem J_iter {x y : Fin 4 → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hs : ∀ t u, hline M x t ≠ hline M y u) :
    J M x y = (∫ t in (0 : ℝ)..2 * Real.pi, ∫ u in (0 : ℝ)..2 * Real.pi, K M (hline M x t) (hline M y u)) ∧
    J M x y = ∫ u in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi, K M (hline M x t) (hline M y u) := by
  have hπ := Real.two_pi_pos
  obtain ⟨δ, hδ0, hmin⟩ := family_apart (ξ := fun _ => x) (fun _ _ => contDiffAt_const) (fun _ _ => hs)
  have cm : ∀ (v : Fin 4 → ℝ), Measurable (hline M v) := fun v => ((Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)).measurable
  have mp := volume_preserving_finTwoArrow ℝ
  have hQ : Q = MeasurableEquiv.finTwoArrow ⁻¹' (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    ext z
    simp only [Q, mem_preimage, mem_prod, mem_Icc, Pi.le_def, Fin.forall_fin_two, MeasurableEquiv.finTwoArrow_apply, Pi.zero_apply]
    tauto
  have hi : IntegrableOn (fun z : ℝ × ℝ => K M (hline M x z.1) (hline M y z.2)) (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) (volume.prod volume) := by
    have : IsFiniteMeasure ((volume.prod volume : Measure (ℝ × ℝ)).restrict (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top⟩
    refine Integrable.of_bound (K_meas ((cm x).comp measurable_fst) ((cm y).comp measurable_snd)).aestronglyMeasurable (1 / δ) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with z hz
    refine (K_le hM (hline_unit hM hx _) (hline_unit hM hy _) (hs _ _)).trans (one_div_le_one_div_of_le hδ0 ?_)
    exact hmin 0 ⟨le_rfl, zero_le_one⟩ ![z.1, z.2] ⟨fun i => by fin_cases i; exacts [hz.1.1, hz.2.1], fun i => by fin_cases i; exacts [hz.1.2, hz.2.2]⟩
  have e : J M x y = ∫ z in Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi), K M (hline M x z.1) (hline M y z.2) ∂(volume.prod volume) := by
    rw [J, hQ]
    exact mp.setIntegral_preimage_emb MeasurableEquiv.finTwoArrow.measurableEmbedding (fun z : ℝ × ℝ => K M (hline M x z.1) (hline M y z.2)) _
  constructor
  · rw [e, setIntegral_prod _ hi, intervalIntegral.integral_of_le hπ.le, integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    simp only
    rw [intervalIntegral.integral_of_le hπ.le, integral_Icc_eq_integral_Ioc]
  · have hsw := hi.swap
    have sw := setIntegral_prod_swap (μ := volume) (ν := volume) (Icc (0 : ℝ) (2 * Real.pi)) (Icc (0 : ℝ) (2 * Real.pi)) fun z : ℝ × ℝ => K M (hline M x z.1) (hline M y z.2)
    refine (e.trans sw.symm).trans ((setIntegral_prod _ hsw).trans ?_)
    rw [intervalIntegral.integral_of_le hπ.le, integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    simp only [Function.comp, Prod.swap]
    rw [intervalIntegral.integral_of_le hπ.le, integral_Icc_eq_integral_Ioc]

/-- When the first circle runs through infinity the integral is `4π pf M`. -/
theorem J_line {y : Fin 4 → ℝ} (hy : y ⬝ᵥ y = 1) (hq : ∀ t, hline M y t ≠ pole) (θ₀ : ℝ) : J M (hline M pole θ₀) y = 4 * Real.pi * pf M := by
  have h1 := hline_unit hM pole_unit θ₀
  have hq' : ∀ u t, hline M y u ≠ hline M pole t := fun u t h => by
    have h2 := hline_symm hM h
    rw [hline_add hM] at h2
    exact hq _ h2.symm
  rw [(J_iter hM h1 hy fun t u h => hq' u (θ₀ + t) (by rw [← hline_add hM, h])).2]
  have inner : ∀ u, ∫ t in (0 : ℝ)..2 * Real.pi, K M (hline M (hline M pole θ₀) t) (hline M y u) = 2 * pf M := fun u => by
    have per : Function.Periodic (fun θ => K M (hline M pole θ) (hline M y u)) (2 * Real.pi) := fun θ => by simp only [hline_periodic]
    have e : ∀ t, K M (hline M (hline M pole θ₀) t) (hline M y u) = (fun θ => K M (hline M pole θ) (hline M y u)) (θ₀ + t) := fun t => by simp only [hline_add hM]
    simp_rw [e]
    rw [intervalIntegral.integral_comp_add_left (fun θ => K M (hline M pole θ) (hline M y u)) θ₀, add_zero, per.intervalIntegral_add_eq θ₀ 0, zero_add]
    exact line_integral hM (hline_unit hM hy u) (fun h => hq u (eq_pole (hline_unit hM hy u) h)) (hq' u)
  simp_rw [inner]
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

theorem zc_lin (w v : Fin 4 → ℝ) (a b : ℝ) : zc M w (a • v + b • (M *ᵥ v)) = ⟨a, b⟩ * zc M w v := by
  apply Complex.ext
  · simp only [zc, add_dotProduct, smul_dotProduct, smul_eq_mul, hM.skew, Complex.mul_re]; ring
  · simp only [zc, add_dotProduct, smul_dotProduct, smul_eq_mul, hM.iso, Complex.mul_im]

/-- A unit vector `a x + b M x` is on the circle through `x`. -/
theorem on_circle {x : Fin 4 → ℝ} (hx : x ⬝ᵥ x = 1) {a b : ℝ} (h : (a • x + b • (M *ᵥ x)) ⬝ᵥ (a • x + b • (M *ᵥ x)) = 1) : ∃ t, a • x + b • (M *ᵥ x) = hline M x t := by
  have h2 : (M *ᵥ x) ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact hM.self x
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hM.iso, hM.self, h2, hx] at h
  obtain ⟨t, c, s⟩ := exists_angle (a := a) (b := b) (by linear_combination h)
  exact ⟨t, by rw [hline, c, s]⟩

/-- Every circle can be moved to infinity without touching the other. -/
theorem J_value {x y : Fin 4 → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : ∀ t u, hline M x t ≠ hline M y u) (hp : ∀ t, hline M x t ≠ pole) (hq : ∀ t, hline M y t ≠ pole) :
    J M x y = 4 * Real.pi * pf M := by
  -- coordinates across the circle through infinity
  have off : ∀ {v : Fin 4 → ℝ}, (∀ t, hline M v t ≠ pole) → ∀ t, v ≠ hline M pole t := fun h t e => h (-t) (hline_symm hM e).symm
  obtain ⟨w, hw, w1, w2⟩ := exists_across hM pole_unit hy (off hq)
  have nz : ∀ {v : Fin 4 → ℝ}, v ⬝ᵥ v = 1 → (∀ t, hline M v t ≠ pole) → zc M w v ≠ 0 := fun hv h h0 => by
    obtain ⟨t, ht⟩ := on_circle_of_zc hM pole_unit hw w1 w2 hv h0
    exact off h t ht
  have zx := nz hx hp
  have zy := nz hy hq
  have zp : zc M w pole = 0 := Complex.ext (by rw [zc, dotProduct_comm]; exact w1) (by
    have := hM.skew pole w; rw [dotProduct_comm, w2] at this; simp only [zc, Complex.zero_im]; linarith)
  have zadd : ∀ u v, zc M w (u + v) = zc M w u + zc M w v := fun u v => by apply Complex.ext <;> simp [zc, add_dotProduct]
  have zsm : ∀ (r : ℝ) v, zc M w (r • v) = r * zc M w v := fun r v => by apply Complex.ext <;> simp [zc, smul_dotProduct]
  -- `x = A + B` with `A` in the plane of `y` and `B` in the plane of infinity
  set c := zc M w x / zc M w y with hc
  set A := c.re • y + c.im • (M *ᵥ y) with hA
  set B := x - A with hB
  have zA : zc M w A = zc M w x := by rw [hA, zc_lin hM, show (⟨c.re, c.im⟩ : ℂ) = c from rfl, hc, div_mul_cancel₀ _ zy]
  have zB : zc M w B = 0 := by
    have : zc M w x = zc M w A + zc M w B := by rw [← zadd, hB, add_sub_cancel]
    rw [zA] at this; linear_combination -this
  have Bp : B = (B ⬝ᵥ pole) • pole + (B ⬝ᵥ (M *ᵥ pole)) • (M *ᵥ pole) := by
    have e := frame hM pole_unit hw w1 w2 B
    rw [show B ⬝ᵥ w = 0 from congrArg Complex.re zB, show B ⬝ᵥ (M *ᵥ w) = 0 from congrArg Complex.im zB, zero_smul, zero_smul, add_zero, add_zero] at e
    exact e
  have ycirc : ∀ {a b : ℝ}, x ≠ a • y + b • (M *ᵥ y) := fun {a b} h => by
    have hu := hx
    rw [h] at hu
    obtain ⟨t, ht⟩ := on_circle hM hy hu
    exact hxy 0 t (by rw [hline_zero, h, ht])
  have B0 : ∀ a b : ℝ, B ≠ a • y + b • (M *ᵥ y) := fun a b h => ycirc (a := a + c.re) (b := b + c.im) (by
    have : x = B + A := by rw [hB, sub_add_cancel]
    rw [this, h, hA]; module)
  -- the family
  let X : ℝ → Fin 4 → ℝ := fun s => (1 - s) • A + B
  have X0 : X 0 = x := by simp [X, hB]
  have zX : ∀ s, zc M w (X s) = ((1 - s : ℝ) : ℂ) * zc M w x := fun s => by simp only [X]; rw [zadd, zsm, zA, zB, add_zero]
  have Xne : ∀ s, X s ≠ 0 := fun s h => B0 (-(1 - s) * c.re) (-(1 - s) * c.im) (by
    have : B = -((1 - s) • A) := (neg_eq_of_add_eq_zero_right h).symm
    rw [this, hA]; module)
  have qpos : ∀ s, 0 < X s ⬝ᵥ X s := fun s => lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (X s i)) fun h => Xne s (dotProduct_self_eq_zero.1 h.symm)
  let ξ : ℝ → Fin 4 → ℝ := fun s => (√(X s ⬝ᵥ X s))⁻¹ • X s
  have ξu : ∀ s, ξ s ⬝ᵥ ξ s = 1 := fun s => by
    simp only [ξ]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (qpos s).le, inv_mul_cancel₀ (qpos s).ne']
  have ξ0 : ξ 0 = x := by simp only [ξ]; rw [X0, hx, Real.sqrt_one, inv_one, one_smul]
  have Xc : ContDiff ℝ 2 X := ((contDiff_const.sub contDiff_id).smul contDiff_const).add contDiff_const
  have qc : ContDiff ℝ 2 fun s => X s ⬝ᵥ X s := by
    have := contDiff_pi.1 Xc
    simp only [dotProduct]
    exact ContDiff.sum fun i _ => (this i).mul (this i)
  have ξc : ∀ s, ContDiffAt ℝ 2 ξ s := fun s => ((qc.contDiffAt.sqrt (qpos s).ne').inv (Real.sqrt_pos.2 (qpos s)).ne').smul Xc.contDiffAt
  have fam := family hM (ξ := ξ) (y := y) (fun s _ => ξc s) (fun s _ => ξu s) hy (fun s hs t h => by
      have h1 := zc_hline hM w (ξ s) t
      rw [h, zp] at h1
      simp only [ξ] at h1
      rw [zsm, zX] at h1
      have h2 : ((1 - s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 hs.2).ne'
      have h3 : (((√(X s ⬝ᵥ X s))⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 (Real.sqrt_pos.2 (qpos s))).ne'
      exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero h3 (mul_ne_zero h2 zx)) h1.symm) hq (fun s _ t u h => by
      have h1 : ξ s = hline M y (u + -t) := by rw [← hline_add hM, ← h, hline_add hM, add_neg_cancel, hline_zero]
      have h2 : X s = √(X s ⬝ᵥ X s) • hline M y (u + -t) := by
        rw [← h1]; simp only [ξ]; rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 (qpos s)).ne', one_smul]
      refine B0 (√(X s ⬝ᵥ X s) * Real.cos (u + -t) - (1 - s) * c.re) (√(X s ⬝ᵥ X s) * Real.sin (u + -t) - (1 - s) * c.im) ?_
      have h3 : B = X s - (1 - s) • A := by simp only [X]; rw [add_sub_cancel_left]
      rw [h3]
      nth_rewrite 1 [h2]
      rw [hA, hline]; module)
  rw [ξ0] at fam
  -- the end of it runs through infinity
  obtain ⟨θ₀, h0⟩ : ∃ θ₀, ξ 1 = hline M pole θ₀ := by
    have e : ξ 1 = ((√(X 1 ⬝ᵥ X 1))⁻¹ * (B ⬝ᵥ pole)) • pole + ((√(X 1 ⬝ᵥ X 1))⁻¹ * (B ⬝ᵥ (M *ᵥ pole))) • (M *ᵥ pole) := by
      have : X 1 = B := by simp [X]
      have k : ∀ k : ℝ, k • X 1 = (k * (B ⬝ᵥ pole)) • pole + (k * (B ⬝ᵥ (M *ᵥ pole))) • (M *ᵥ pole) := fun k => by
        rw [this]
        conv_lhs => rw [Bp]
        module
      exact k _
    have hu := ξu 1
    rw [e] at hu ⊢
    exact on_circle hM pole_unit hu
  rw [fam, h0, J_line hM hy hq]

/-- **Any two circles of Hopf's fibration are linked exactly once**: Gauss's linking integral of the two curves in space is the hand `pf M` of the fibration. -/
theorem hopf_gauss {x y : Fin 4 → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : ∀ t u, hline M x t ≠ hline M y u) (hp : ∀ t, hline M x t ≠ pole) (hq : ∀ t, hline M y t ≠ pole) :
    gaussLink (fun t => st (hline M x t)) (fun u => st (hline M y u)) = pf M := by
  have dd : ∀ {v : Fin 4 → ℝ}, v ⬝ᵥ v = 1 → (∀ t, hline M v t ≠ pole) → ∀ t, deriv (fun t => st (hline M v t)) t = dst (hline M v t) (M *ᵥ hline M v t) := fun hv h t =>
    (st_deriv (hline_deriv hM _ t) fun h1 => h t (eq_pole (hline_unit hM hv t) h1)).deriv
  have h1 := (J_iter hM hx hy hxy).1
  rw [J_value hM hx hy hxy hp hq] at h1
  simp only [gaussLink, dd hx hp, dd hy hq]
  simp only [K] at h1
  rw [← h1]
  have := Real.pi_pos
  field_simp

/-- **Linked once**: the linking number is `1` or `−1`. -/
theorem hopf_linked_once {x y : Fin 4 → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : ∀ t u, hline M x t ≠ hline M y u) (hp : ∀ t, hline M x t ≠ pole) (hq : ∀ t, hline M y t ≠ pole) :
    |gaussLink (fun t => st (hline M x t)) (fun u => st (hline M y u))| = 1 := by
  rw [hopf_gauss hM hx hy hxy hp hq]
  rw [← Real.sqrt_sq_eq_abs, pf_sq hM, Real.sqrt_one]

end

end RH.HopfLink
