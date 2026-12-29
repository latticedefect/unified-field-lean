import Vendor.Whole.Dec28.HopfLink.Deform
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Dirac's string

Tom, 2026-12-28: "Prove Gauss's integral is always a whole number".

The element of Gauss's integral, `W(r, v, w) = r · (v × w)/|r|³`, is the magnetic field of a monopole at the origin. It has no potential on all of space without the origin, but it has one off a half line, Dirac's
string.

* `Apot a r v = a · (r × v)/(|r| (|r| + a·r))`: the potential whose string runs along `−a`. **`curl_Apot`**: its curl is `W`.
* `Gs a b r = |r| (1 + a·b) + a·r + b·r + i a·(b × r)`: zero only on the strings (`normSq_Gs`), and **`string_moves`**: its angle turns at half the rate of the difference of the two potentials.
* `winding`: a closed curve in the plane without zero turns a whole number of times.
* **`dirac_string`**: so round any closed curve that misses both strings the two potentials have circulations that differ by a whole multiple of `4π`. This is Dirac's condition: the string cannot be seen by a
  charge whose phase turns once for `4π`.
* `exists_free`: for every closed curve there is a string that misses it, because the cone over the curve is a surface and does not fill space.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HopfLink

open Set MeasureTheory Filter Topology

/-- The product of two vectors in space. -/
def dot3 (a b : V3) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- The length. -/
abbrev len (r : V3) : ℝ := √(nsq r)

theorem len_sq (r : V3) : len r ^ 2 = nsq r := Real.sq_sqrt (nsq_nonneg r)

/-- How far `r` is from the string along `−a`: zero on the string only. -/
def free (a r : V3) : ℝ := len r + dot3 a r

/-- **Dirac's potential**, with the string along `−a`. -/
def Apot (a r v : V3) : ℝ := det3 a r v / (len r * free a r)

theorem len_pos_of_free {a r : V3} (h : 0 < free a r) : 0 < len r := by
  refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h0 => ?_
  have h1 : nsq r = 0 := by rw [← len_sq, ← h0]; ring
  have h2 : r = 0 := by
    by_contra hne
    exact (nsq_pos hne).ne' h1
  rw [free, ← h0, h2] at h
  simp [dot3] at h

/-! ## 1. Its curl is the field of the monopole -/

/-- The derivative of the potential in the direction `w`. -/
def dApot (a r w v : V3) : ℝ := det3 a w v / (len r * free a r) - det3 a r v * (dot3 r w / len r * free a r + len r * (dot3 r w / len r + dot3 a w)) / (len r * free a r) ^ 2

theorem len_deriv {R : ℝ → V3} {R' : V3} {τ : ℝ} (hR : HasDerivAt R R' τ) (h : 0 < len (R τ)) : HasDerivAt (fun τ => len (R τ)) (dot3 (R τ) R' / len (R τ)) τ := by
  have r := hasDerivAt_pi.1 hR
  have hn : nsq (R τ) ≠ 0 := by rw [← len_sq]; positivity
  have hq : HasDerivAt (fun τ => nsq (R τ)) (2 * dot3 (R τ) R') τ := by
    unfold nsq dot3
    exact ((((r 0).fun_pow 2).add ((r 1).fun_pow 2)).add ((r 2).fun_pow 2)).congr_deriv (by push_cast; ring)
  exact (hq.sqrt hn).congr_deriv (by field_simp)

theorem dot_deriv (a : V3) {R : ℝ → V3} {R' : V3} {τ : ℝ} (hR : HasDerivAt R R' τ) : HasDerivAt (fun τ => dot3 a (R τ)) (dot3 a R') τ := by
  have r := hasDerivAt_pi.1 hR
  exact (((r 0).const_mul (a 0)).add ((r 1).const_mul (a 1))).add ((r 2).const_mul (a 2))

theorem det_deriv (a v : V3) {R : ℝ → V3} {R' : V3} {τ : ℝ} (hR : HasDerivAt R R' τ) : HasDerivAt (fun τ => det3 a (R τ) v) (det3 a R' v) τ := by
  have r := hasDerivAt_pi.1 hR
  unfold det3
  exact (((((r 1).mul_const (v 2)).sub ((r 2).mul_const (v 1))).const_mul (a 0)).sub ((((r 0).mul_const (v 2)).sub ((r 2).mul_const (v 0))).const_mul (a 1))).add
    ((((r 0).mul_const (v 1)).sub ((r 1).mul_const (v 0))).const_mul (a 2))

theorem Apot_deriv {a v : V3} {R : ℝ → V3} {R' : V3} {τ : ℝ} (hR : HasDerivAt R R' τ) (h : 0 < free a (R τ)) : HasDerivAt (fun τ => Apot a (R τ) v) (dApot a (R τ) R' v) τ := by
  have hl := len_pos_of_free h
  have d1 := len_deriv hR hl
  have d2 : HasDerivAt (fun τ => free a (R τ)) (dot3 (R τ) R' / len (R τ) + dot3 a R') τ := d1.add (dot_deriv a hR)
  refine ((det_deriv a v hR).fun_div (d1.fun_mul d2) (by positivity)).congr_deriv ?_
  rw [dApot]; field_simp

/-- **The curl of Dirac's potential is Gauss's element.** -/
theorem curl_Apot {a r : V3} (ha : nsq a = 1) (h : 0 < free a r) (v w : V3) : dApot a r v w - dApot a r w v = W r v w := by
  have hl := len_pos_of_free h
  have hl2 := len_sq r
  have hs : free a r = len r + dot3 a r := rfl
  rw [W, dApot, dApot]
  generalize free a r = s at *
  change _ = det3 r v w / len r ^ 3
  generalize len r = N at *
  have k : det3 a r w * (dot3 r v * (s + N) + N ^ 2 * dot3 a v) - det3 a r v * (dot3 r w * (s + N) + N ^ 2 * dot3 a w) = 2 * N ^ 2 * s * det3 a v w - s ^ 2 * det3 r v w := by
    rw [hs, hl2]
    unfold nsq at ha
    have e : det3 a r w * (dot3 r v * (N + dot3 a r + N) + nsq r * dot3 a v) - det3 a r v * (dot3 r w * (N + dot3 a r + N) + nsq r * dot3 a w) =
        det3 a v w * ((N + dot3 a r + N) * nsq r + nsq r * dot3 a r) - det3 r v w * ((N + dot3 a r + N) * dot3 a r + nsq r * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2)) := by simp only [det3, dot3, nsq]; ring
    rw [e, ha]
    linear_combination det3 r v w * hl2
  have a1 : det3 a w v = -det3 a v w := by simp only [det3]; ring
  rw [a1]
  field_simp
  linear_combination -k

/-! ## 2. Moving the string -/

/-- The number whose angle is half the difference of two potentials. -/
def Gs (a b r : V3) : ℂ := ⟨len r * (1 + dot3 a b) + dot3 a r + dot3 b r, det3 a b r⟩

/-- **It is zero only on a string.** -/
theorem normSq_Gs {a b : V3} (ha : nsq a = 1) (hb : nsq b = 1) (r : V3) : Complex.normSq (Gs a b r) = 2 * (1 + dot3 a b) * free a r * free b r := by
  have hl2 := len_sq r
  rw [Gs, Complex.normSq_mk, free, free]
  generalize len r = N at *
  have g : det3 a b r ^ 2 = nsq a * nsq b * nsq r + 2 * dot3 a b * dot3 a r * dot3 b r - nsq a * dot3 b r ^ 2 - nsq b * dot3 a r ^ 2 - nsq r * dot3 a b ^ 2 := by simp only [det3, dot3, nsq]; ring
  rw [ha, hb, ← hl2] at g
  linear_combination g

theorem Gs_ne {a b r : V3} (ha : nsq a = 1) (hb : nsq b = 1) (hab : 0 < 1 + dot3 a b) (h1 : 0 < free a r) (h2 : 0 < free b r) : Gs a b r ≠ 0 := fun h => by
  have := normSq_Gs ha hb r
  rw [h, map_zero] at this
  have : 0 < 2 * (1 + dot3 a b) * free a r * free b r := by positivity
  linarith

/-- The velocity of that number. -/
def dGs (a b r v : V3) : ℂ := ⟨dot3 r v / len r * (1 + dot3 a b) + dot3 a v + dot3 b v, det3 a b v⟩

theorem Gs_deriv (a b : V3) {R : ℝ → V3} {R' : V3} {τ : ℝ} (hR : HasDerivAt R R' τ) (h : 0 < len (R τ)) : HasDerivAt (fun τ => Gs a b (R τ)) (dGs a b (R τ) R') τ := by
  have r := hasDerivAt_pi.1 hR
  have d1 := (((len_deriv hR h).mul_const (1 + dot3 a b)).add (dot_deriv a hR)).add (dot_deriv b hR)
  have d2 : HasDerivAt (fun τ => det3 a b (R τ)) (det3 a b R') τ := by
    unfold det3
    exact (((((r 2).const_mul (b 1)).sub ((r 1).const_mul (b 2))).const_mul (a 0)).sub ((((r 2).const_mul (b 0)).sub ((r 0).const_mul (b 2))).const_mul (a 1))).add
      ((((r 1).const_mul (b 0)).sub ((r 0).const_mul (b 1))).const_mul (a 2))
  have e1 := (d1.ofReal_comp).add ((d2.ofReal_comp).mul_const Complex.I)
  refine (e1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  · apply Complex.ext <;> simp [dGs]
  · apply Complex.ext <;> simp [Gs]

/-- **The angle of `Gs` turns at half the difference of the two potentials.** -/
theorem string_moves {a b r : V3} (ha : nsq a = 1) (hb : nsq b = 1) (hab : 0 < 1 + dot3 a b) (h1 : 0 < free a r) (h2 : 0 < free b r) (v : V3) :
    (dGs a b r v / Gs a b r).im = (Apot a r v - Apot b r v) / 2 := by
  have hl := len_pos_of_free h1
  have hl2 := len_sq r
  have hn := normSq_Gs ha hb r
  have hn0 : 0 < 2 * (1 + dot3 a b) * free a r * free b r := by positivity
  rw [Complex.div_im, hn, Apot, Apot]
  simp only [dGs, Gs]
  have e1 : free a r = len r + dot3 a r := rfl
  have e2 : free b r = len r + dot3 b r := rfl
  generalize free a r = s at *
  generalize free b r = s' at *
  generalize len r = N at *
  have p0 : nsq r * det3 a b v - dot3 r v * det3 a b r = dot3 b r * det3 a r v - dot3 a r * det3 b r v := by simp only [det3, dot3, nsq]; ring
  have p1 : dot3 a r * det3 a b v - dot3 a v * det3 a b r = dot3 a b * det3 a r v - nsq a * det3 b r v := by simp only [det3, dot3, nsq]; ring
  have p2 : dot3 b r * det3 a b v - dot3 b v * det3 a b r = nsq b * det3 a r v - dot3 a b * det3 b r v := by simp only [det3, dot3, nsq]; ring
  rw [ha] at p1
  rw [hb] at p2
  have hc := hab.ne'
  field_simp
  rw [e1, e2]
  linear_combination (1 + dot3 a b) * p0 + N * p1 + N * p2 + (1 + dot3 a b) * det3 a b v * hl2

/-! ## 3. A closed curve turns a whole number of times -/

/-- **The winding number is whole.** -/
theorem winding {z z' : ℝ → ℂ} (hz : ∀ t, HasDerivAt z (z' t) t) (hc : Continuous z') (h0 : ∀ t, z t ≠ 0) {T : ℝ} (hT : z T = z 0) : ∃ k : ℤ, ∫ t in (0 : ℝ)..T, z' t / z t = k * (2 * Real.pi * Complex.I) := by
  have cz : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  have cq : Continuous fun t => z' t / z t := hc.div cz h0
  let g : ℝ → ℂ := fun s => ∫ t in (0 : ℝ)..s, z' t / z t
  have hg : ∀ s, HasDerivAt g (z' s / z s) s := fun s => intervalIntegral.integral_hasDerivAt_right (cq.intervalIntegrable _ _) (cq.stronglyMeasurableAtFilter _ _) cq.continuousAt
  have hh : ∀ s, HasDerivAt (fun s => z s * Complex.exp (-(g s))) 0 s := fun s => by
    refine ((hz s).mul (hg s).neg.cexp).congr_deriv ?_
    have := h0 s
    field_simp; ring
  have c := is_const_of_deriv_eq_zero (fun s => (hh s).differentiableAt) (fun s => (hh s).deriv) T 0
  have g0 : g 0 = 0 := intervalIntegral.integral_same
  rw [hT, g0, neg_zero, Complex.exp_zero, mul_one] at c
  have e : Complex.exp (-(g T)) = 1 := mul_left_cancel₀ (h0 0) (by rw [c, mul_one])
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e
  exact ⟨-n, by show g T = _; push_cast; linear_combination -hn⟩

/-! ## 4. Continuity, and a string that misses the curve -/

theorem dot3_cont : Continuous fun p : V3 × V3 => dot3 p.1 p.2 := by unfold dot3; fun_prop
theorem det3_cont : Continuous fun p : V3 × V3 × V3 => det3 p.1 p.2.1 p.2.2 := by unfold det3; fun_prop
theorem len_cont : Continuous len := by unfold len nsq; fun_prop
theorem free_cont (a : V3) : Continuous (free a) := len_cont.add (dot3_cont.comp (continuous_const.prodMk continuous_id))

theorem Apot_cont {A : Type*} [TopologicalSpace A] {a : V3} {r v : A → V3} (hr : Continuous r) (hv : Continuous v) (h : ∀ t, 0 < free a (r t)) : Continuous fun t => Apot a (r t) (v t) :=
  (det3_cont.comp (continuous_const.prodMk (hr.prodMk hv))).div ((len_cont.comp hr).mul ((free_cont a).comp hr)) fun t => (mul_pos (len_pos_of_free (h t)) (h t)).ne'

theorem dGs_cont {A : Type*} [TopologicalSpace A] {a b : V3} {r v : A → V3} (hr : Continuous r) (hv : Continuous v) (h : ∀ t, 0 < len (r t)) : Continuous fun t => dGs a b (r t) (v t) := by
  have e : (fun t => dGs a b (r t) (v t)) = fun t => ((dot3 (r t) (v t) / len (r t) * (1 + dot3 a b) + dot3 a (v t) + dot3 b (v t) : ℝ) : ℂ) + ((det3 a b (v t) : ℝ) : ℂ) * Complex.I := funext fun t => by
    apply Complex.ext <;> simp [dGs]
  rw [e]
  have c1 : Continuous fun t => dot3 (r t) (v t) / len (r t) := (dot3_cont.comp (hr.prodMk hv)).div (len_cont.comp hr) fun t => (h t).ne'
  have c2 : ∀ a : V3, Continuous fun t => dot3 a (v t) := fun a => dot3_cont.comp (continuous_const.prodMk hv)
  have c3 : Continuous fun t => det3 a b (v t) := det3_cont.comp (continuous_const.prodMk (continuous_const.prodMk hv))
  exact (Complex.continuous_ofReal.comp (((c1.mul continuous_const).add (c2 a)).add (c2 b))).add ((Complex.continuous_ofReal.comp c3).mul continuous_const)

/-- A closed curve that misses the origin. -/
structure Loop (r r' : ℝ → V3) (T : ℝ) : Prop where
  deriv : ∀ t, HasDerivAt r (r' t) t
  cont : Continuous r'
  closed : r T = r 0

theorem Loop.continuous {r r' : ℝ → V3} {T : ℝ} (h : Loop r r' T) : Continuous r := continuous_iff_continuousAt.2 fun t => (h.deriv t).continuousAt

/-- Two strings that are not opposite. -/
theorem string_step {r r' : ℝ → V3} {T : ℝ} (h : Loop r r' T) {a b : V3} (ha : nsq a = 1) (hb : nsq b = 1) (hab : 0 < 1 + dot3 a b) (h1 : ∀ t, 0 < free a (r t)) (h2 : ∀ t, 0 < free b (r t)) :
    ∃ k : ℤ, (∫ t in (0 : ℝ)..T, Apot a (r t) (r' t)) - ∫ t in (0 : ℝ)..T, Apot b (r t) (r' t) = 4 * Real.pi * k := by
  have hl : ∀ t, 0 < len (r t) := fun t => len_pos_of_free (h1 t)
  have cz := dGs_cont (a := a) (b := b) h.continuous h.cont hl
  have ne : ∀ t, Gs a b (r t) ≠ 0 := fun t => Gs_ne ha hb hab (h1 t) (h2 t)
  have dz := fun t => Gs_deriv a b (h.deriv t) (hl t)
  obtain ⟨k, hk⟩ := winding dz cz ne (by rw [h.closed])
  have cq : Continuous fun t => dGs a b (r t) (r' t) / Gs a b (r t) := cz.div (continuous_iff_continuousAt.2 fun t => (dz t).continuousAt) ne
  have him : ∫ t in (0 : ℝ)..T, (dGs a b (r t) (r' t) / Gs a b (r t)).im = 2 * Real.pi * k := by
    have e := Complex.imCLM.intervalIntegral_comp_comm (cq.intervalIntegrable (μ := volume) 0 T)
    rw [hk] at e
    simp only [Complex.imCLM_apply] at e
    rw [e]; simp; ring
  simp_rw [fun t => string_moves ha hb hab (h1 t) (h2 t) (r' t)] at him
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub ((Apot_cont h.continuous h.cont h1).intervalIntegrable _ _) ((Apot_cont h.continuous h.cont h2).intervalIntegrable _ _)] at him
  exact ⟨k, by linear_combination 2 * him⟩

theorem nsq_smul (c : ℝ) (v : V3) : nsq (c • v) = c ^ 2 * nsq v := by simp only [nsq, Pi.smul_apply, smul_eq_mul]; ring

/-- The unit vector along `v`. -/
def unit (v : V3) : V3 := (len v)⁻¹ • v

theorem unit_nsq {v : V3} (hv : v ≠ 0) : nsq (unit v) = 1 := by
  have := nsq_pos hv
  rw [unit, nsq_smul, inv_pow, len_sq, inv_mul_cancel₀ this.ne']

/-- `r` is free of the string along `−v` unless `v` is a multiple of `r`. -/
theorem free_of_not_mul {v r : V3} (hv : v ≠ 0) (hr : r ≠ 0) (h : ∀ s : ℝ, v ≠ s • r) : 0 < free (unit v) r := by
  have hu := unit_nsq hv
  have hl : 0 < len r := Real.sqrt_pos.2 (nsq_pos hr)
  have hl2 := len_sq r
  by_contra hn
  have hn := not_lt.1 hn
  have e : nsq (len r • unit v + r) = 2 * len r * free (unit v) r := by
    have : nsq (len r • unit v + r) = len r ^ 2 * nsq (unit v) + 2 * len r * dot3 (unit v) r + nsq r := by simp only [nsq, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, hu, free]; linear_combination -hl2
  have z : len r • unit v + r = 0 := by
    by_contra h0
    have := nsq_pos h0
    rw [e] at this
    nlinarith
  have hlv : 0 < len v := Real.sqrt_pos.2 (nsq_pos hv)
  refine h (-(len v / len r)) ?_
  have z2 : r = -(len r • unit v) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact z
  generalize len r = L at *
  rw [z2, unit, smul_neg, neg_smul, neg_neg, smul_smul, smul_smul, show len v / L * L * (len v)⁻¹ = 1 by field_simp, one_smul]

/-- **For every closed curve and any two directions there is a string that misses the curve and is not opposite to either.** -/
theorem exists_free {r : ℝ → V3} (hr : ContDiff ℝ 1 r) (h0 : ∀ t, r t ≠ 0) {a b : V3} (ha : nsq a = 1) (hb : nsq b = 1) :
    ∃ c : V3, nsq c = 1 ∧ (∀ t, 0 < free c (r t)) ∧ 0 < 1 + dot3 a c ∧ 0 < 1 + dot3 b c := by
  let f : ℝ × ℝ → V3 := fun p => p.1 • r p.2
  let g : V3 → ℝ → V3 := fun a s => s • a
  have hf : ContDiff ℝ 1 f := contDiff_fst.smul (hr.comp contDiff_snd)
  have hg : ∀ a, ContDiff ℝ 1 (g a) := fun a => contDiff_id.smul contDiff_const
  have d : dimH (range f ∪ (range (g a) ∪ range (g b))) < Module.finrank ℝ V3 := by
    rw [dimH_union, dimH_union]
    have e1 := hf.dimH_range_le
    have e2 := (hg a).dimH_range_le
    have e3 := (hg b).dimH_range_le
    have e4 : Module.finrank ℝ V3 = 3 := by simp
    rw [e4]
    refine max_lt (e1.trans_lt ?_) (max_lt (e2.trans_lt ?_) (e3.trans_lt ?_)) <;> norm_num [Module.finrank_prod]
  obtain ⟨v, hv⟩ := (dense_compl_of_dimH_lt_finrank d).nonempty
  simp only [mem_compl_iff, mem_union, mem_range, not_or, not_exists] at hv
  obtain ⟨v1, v2, v3⟩ := hv
  have hv0 : v ≠ 0 := fun h => v2 0 (by simp [g, h])
  have side : ∀ {a : V3}, nsq a = 1 → (∀ s : ℝ, ¬g a s = v) → 0 < 1 + dot3 a (unit v) := fun {a} ha h => by
    have a0 : a ≠ 0 := fun h0 => by rw [h0] at ha; simp [nsq] at ha
    have k := free_of_not_mul hv0 a0 fun s hs => h s hs.symm
    have l1 : len a = 1 := by rw [len, ha, Real.sqrt_one]
    rw [free, l1] at k
    have : dot3 (unit v) a = dot3 a (unit v) := by simp only [dot3]; ring
    rwa [this] at k
  exact ⟨unit v, unit_nsq hv0, fun t => free_of_not_mul hv0 (h0 t) fun s hs => v1 (s, t) hs.symm, side ha v2, side hb v3⟩

/-- **Dirac's condition**: round a closed curve that misses both strings, the potentials with the strings `−a` and `−b` have circulations that differ by a whole multiple of `4π`. -/
theorem dirac_string {r r' : ℝ → V3} {T : ℝ} (h : Loop r r' T) {a b : V3} (ha : nsq a = 1) (hb : nsq b = 1) (h1 : ∀ t, 0 < free a (r t)) (h2 : ∀ t, 0 < free b (r t)) :
    ∃ k : ℤ, (∫ t in (0 : ℝ)..T, Apot a (r t) (r' t)) - ∫ t in (0 : ℝ)..T, Apot b (r t) (r' t) = 4 * Real.pi * k := by
  have hd : deriv r = r' := funext fun t => (h.deriv t).deriv
  have hc : ContDiff ℝ 1 r := contDiff_one_iff_deriv.2 ⟨fun t => (h.deriv t).differentiableAt, by rw [hd]; exact h.cont⟩
  have h0 : ∀ t, r t ≠ 0 := fun t e => by
    have := len_pos_of_free (h1 t)
    rw [e] at this; simp [len, nsq] at this
  obtain ⟨c, hc1, hc2, hc3, hc4⟩ := exists_free hc h0 ha hb
  obtain ⟨k, hk⟩ := string_step h ha hc1 hc3 h1 hc2
  obtain ⟨m, hm⟩ := string_step h hb hc1 hc4 h2 hc2
  exact ⟨k - m, by push_cast; linear_combination hk - hm⟩

end RH.HopfLink
