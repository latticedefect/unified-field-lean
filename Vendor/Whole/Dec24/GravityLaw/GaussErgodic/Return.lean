import Vendor.Whole.Dec24.GravityLaw.GaussErgodic.FlowErgodic
import Vendor.Whole.Dec24.GravityLaw.GaussErgodic.BklTwo

/-!
# The return map of the billiard to the wall `x = 0` is the two-sided epoch map

* `wallSec`: the states that leave the wall `x = 0`, `y > 1`, into the table. `goodSec` are the generic ones.
* `secC`: the coordinates of such a state. The geodesic runs from `−y/p` to `y p`; `secC` is that pair, or the pair of
  reciprocals when `y p < 1`, so that the forward endpoint is above `1`. `secC_bijOn`: it is a bijection of `goodSec` with
  the generic pairs `a < 0`, `b > 1`.
* `returnTime`, `returnMap`: the first positive time at which the billiard flow is again on `wallSec`, and the state then.
* `returnMap_conj`, `returnMap_conjugate`: **`secC ∘ returnMap = bklTwo ∘ secC`**, all three maps bijections: one return
  to the wall is one epoch of `bkl`.

On the path: it derives the epoch map of the record from the billiard's law of motion.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.GaussErgodic

open MeasureTheory Set Filter Topology RH.BilliardBound

/-- The states that leave the wall `x = 0` of the table. -/
def wallSec : Set BState := {s | s.1 ∈ Edge 0 ∧ 0 < s.2}

/-- The velocity of a state of `wallSec` points into the table. -/
theorem wallSec_inward {s : BState} (h : s ∈ wallSec) : 0 < vel s 0 := by
  have h1 : 0 < s.1.2 := edge_height h.1
  have h2 : 0 < s.2 := h.2
  have := one_add_sq_pos s.2
  rw [vel_zero]; positivity

/-- The pair with forward endpoint above `1`. -/
def cn (z : ℝ × ℝ) : ℝ × ℝ := if 1 < z.2 then z else (z.1⁻¹, z.2⁻¹)

/-- The coordinates of a state on the wall `x = 0`: its endpoints `(−y/p, y p)`, inverted when `y p < 1`. -/
def secC (s : BState) : ℝ × ℝ := cn (-(s.1.2 / s.2), s.1.2 * s.2)

/-- The generic states of `wallSec`. -/
def goodSec : Set BState := {z | z ∈ wallSec ∧ ∃ s : GState, s ∈ TP ∧ toB s.1 = z}

/-- The generic pairs of `epDom`. -/
def goodEp : Set (ℝ × ℝ) := {z | z ∈ epDom ∧ GoodPair z}

theorem ae_goodEp : ∀ᵐ z ∂(pm.restrict epDom), z ∈ goodEp := by
  filter_upwards [ae_restrict_mem measurableSet_epDom, ae_restrict_of_ae (pm_ac.ae_le ae_good)] with z h1 h2
  exact ⟨h1, h2⟩

/-! ## 1. States on the line `x = 0` -/

/-- The point of a state is on the line `x = 0`, moving to the right. -/
def OnAxis (s : GState) : Prop := wf 0 s.1 = 0 ∧ 0 < s.1.2

theorem OnAxis.facts {s : GState} (h : OnAxis s) :
    (toB s.1).1.1 = 0 ∧ s.1.1.1 < 0 ∧ 0 < s.1.1.2 ∧ s.1.1.1 = -((toB s.1).1.2 / s.1.2) ∧
      s.1.1.2 = (toB s.1).1.2 * s.1.2 ∧ (toB s.1).1.2 ^ 2 = -(s.1.1.1 * s.1.1.2) := by
  obtain ⟨h0, hp⟩ := h
  have q := one_add_sq_pos s.1.2
  have hy := toB_height s
  have hx : (toB s.1).1.1 = 0 := by
    rw [wf_zero] at h0; exact (mul_eq_zero.1 h0).resolve_left q.ne'
  have h0' : s.1.1.1 * s.1.2 ^ 2 + s.1.1.2 = 0 := h0
  have hyd : (toB s.1).1.2 = -(s.1.1.1 * s.1.2) := by
    show (s.1.1.2 - s.1.1.1) * s.1.2 / (1 + s.1.2 ^ 2) = _
    rw [div_eq_iff q.ne']; linear_combination s.1.2 * h0'
  have ha : s.1.1.1 < 0 := by
    rw [hyd] at hy
    by_contra hcon
    have := mul_nonneg (not_lt.1 hcon) hp.le
    linarith
  have hb : s.1.1.2 = -(s.1.1.1 * s.1.2 ^ 2) := by linarith
  refine ⟨hx, ha, ?_, ?_, ?_, ?_⟩
  · rw [hb]; have := mul_neg_of_neg_of_pos ha (show 0 < s.1.2 ^ 2 by positivity); linarith
  · rw [hyd]; field_simp
  · rw [hyd, hb]; ring
  · rw [hyd, hb]; ring

/-- A state on the axis above the corner leaves the wall into the table. -/
theorem OnAxis.sec {s : GState} (h : OnAxis s) (hy : 1 < (toB s.1).1.2) :
    s ∈ TP ∧ toB s.1 ∈ wallSec ∧ secC (toB s.1) = cn s.1.1 := by
  obtain ⟨hx, ha, hb, h1, h2, h3⟩ := h.facts
  have q := one_add_sq_pos s.1.2
  refine ⟨fun i => ?_, ⟨⟨hx, hy⟩, h.2⟩, ?_⟩
  · fin_cases i
    · exact Or.inr ⟨h.1, ha⟩
    · refine Or.inl ?_
      show 0 < wf 1 s.1
      rw [wf_one, hx]; linarith
    · refine Or.inl ?_
      show 0 < wf 2 s.1
      rw [wf_two, hx]
      exact mul_pos q (by nlinarith)
  · unfold secC
    congr 1
    exact Prod.ext h1.symm h2.symm

theorem corner_ne {s : GState} (h : OnAxis s) : (toB s.1).1.2 ≠ 1 := by
  intro hy
  have h3 := h.facts.2.2.2.2.2
  rw [hy] at h3
  exact s.2.1.noCorner.1 (by linarith)

theorem r2_axis {s : GState} (h : OnAxis s) : OnAxis (r2 • s) ∧ (r2 • s).1.1 = (s.1.1.1⁻¹, s.1.1.2⁻¹) ∧
    (toB (r2 • s).1).1.2 = ((toB s.1).1.2)⁻¹ := by
  obtain ⟨hx, ha, hb, h1, h2, h3⟩ := h.facts
  have e : (r2 • s).1 = ((s.1.1.1⁻¹, s.1.1.2⁻¹), -(s.1.2 * (s.1.1.1 / s.1.1.2))) := act_r2 s.1
  have hA : OnAxis (r2 • s) := by
    have h0' : s.1.1.1 * s.1.2 ^ 2 + s.1.1.2 = 0 := h.1
    constructor
    · rw [e]
      show s.1.1.1⁻¹ * (-(s.1.2 * (s.1.1.1 / s.1.1.2))) ^ 2 + s.1.1.2⁻¹ = 0
      have ha' := ha.ne
      have hb' := hb.ne'
      field_simp
      linear_combination h0'
    · rw [e]
      show 0 < -(s.1.2 * (s.1.1.1 / s.1.1.2))
      have := mul_neg_of_pos_of_neg h.2 (div_neg_of_neg_of_pos ha hb)
      linarith
  refine ⟨hA, by rw [e], ?_⟩
  have h4 := hA.facts.2.2.2.2.2
  have hy := toB_height s
  have hy' := toB_height (r2 • s)
  rw [show (r2 • s).1.1.1 = s.1.1.1⁻¹ by rw [e], show (r2 • s).1.1.2 = s.1.1.2⁻¹ by rw [e]] at h4
  have h5 : (toB (r2 • s).1).1.2 ^ 2 = ((toB s.1).1.2⁻¹) ^ 2 := by
    rw [h4, inv_pow, h3, ← mul_inv, ← inv_neg]
  exact (pow_left_inj₀ hy'.le (inv_pos.2 hy).le two_ne_zero).1 h5

/-- **Folding a state on the axis gives a state of the wall, with the endpoints normalised.** -/
theorem fold_axis {s : GState} (h : OnAxis s) : toB (fold s).1 ∈ goodSec ∧ secC (toB (fold s).1) = cn s.1.1 := by
  rcases lt_or_gt_of_ne (corner_ne h) with hy | hy
  · obtain ⟨h1, h2, h3⟩ := r2_axis h
    have hy' : 1 < (toB (r2 • s).1).1.2 := by
      rw [h3]; exact (one_lt_inv₀ (toB_height s)).2 hy
    obtain ⟨k1, k2, k3⟩ := h1.sec hy'
    rw [fold_eq k1]
    refine ⟨⟨k2, _, k1, rfl⟩, ?_⟩
    rw [k3, h2]
    have hb : 0 < s.1.1.2 := h.facts.2.2.1
    have hb1 : s.1.1.2 ≠ 1 := s.2.1.2.1.ne_one
    unfold cn
    rcases lt_or_gt_of_ne hb1 with hb2 | hb2
    · rw [if_pos (show 1 < s.1.1.2⁻¹ from (one_lt_inv₀ hb).2 hb2), if_neg (not_lt.2 hb2.le)]
    · rw [if_neg (not_lt.2 (inv_lt_one_of_one_lt₀ hb2).le), if_pos hb2, inv_inv, inv_inv]
  · obtain ⟨k1, k2, k3⟩ := h.sec hy
    rw [fold_of_TP k1]
    exact ⟨⟨k2, _, k1, rfl⟩, k3⟩

/-! ## 2. Inside the ideal triangle -/

/-- The point is inside the ideal triangle with vertices `0`, `1`, `∞`. -/
def InD (z : ℝ × ℝ) : Prop := 0 < z.1 ∧ z.1 < 1 ∧ 0 < z.1 ^ 2 + z.2 ^ 2 - z.1

theorem point_r1 (s : GState) : (toB (r1 • s).1).1 = (1 - (toB s.1).1.1, (toB s.1).1.2) := by
  have e : (r1 • s).1 = ((1 - s.1.1.1, 1 - s.1.1.2), -s.1.2) := act_r1 s.1
  have q := one_add_sq_pos s.1.2
  rw [e]
  simp only [toB, neg_sq, Prod.mk.injEq]
  constructor
  · field_simp; ring
  · congr 1; ring

theorem point_r2 (s : GState) : (toB (r2 • s).1).1 =
    ((toB s.1).1.1 / ((toB s.1).1.1 ^ 2 + (toB s.1).1.2 ^ 2),
      (toB s.1).1.2 / ((toB s.1).1.1 ^ 2 + (toB s.1).1.2 ^ 2)) := by
  have e : (r2 • s).1 = ((s.1.1.1⁻¹, s.1.1.2⁻¹), -(s.1.2 * (s.1.1.1 / s.1.1.2))) := act_r2 s.1
  have q := one_add_sq_pos s.1.2
  have ha : s.1.1.1 ≠ 0 := s.2.1.1.ne_zero
  have hb : s.1.1.2 ≠ 0 := s.2.1.2.1.ne_zero
  have hn : (toB s.1).1.1 ^ 2 + (toB s.1).1.2 ^ 2 =
      (s.1.1.1 ^ 2 * s.1.2 ^ 2 + s.1.1.2 ^ 2) / (1 + s.1.2 ^ 2) := by
    simp only [toB]; field_simp; ring
  have hN : 0 < s.1.1.1 ^ 2 * s.1.2 ^ 2 + s.1.1.2 ^ 2 := by positivity
  have hd : 1 + (-(s.1.2 * (s.1.1.1 / s.1.1.2))) ^ 2 =
      (s.1.1.1 ^ 2 * s.1.2 ^ 2 + s.1.1.2 ^ 2) / s.1.1.2 ^ 2 := by field_simp; ring
  rw [hn, e]
  simp only [toB]
  rw [hd]
  simp only [Prod.mk.injEq]
  constructor
  · field_simp
  · field_simp
    ring

theorem point_height (s : GState) : 0 < (toB s.1).1.2 := toB_height s

/-- A point of the ideal triangle is folded into the closed table inside the ideal triangle. -/
theorem closed_D (s : GState) (h : InD (toB s.1).1) :
    ∃ g : G2, InD (toB (g • s).1).1 ∧ ∀ i, 0 ≤ wf i (g • s).1 := by
  -- three reflections suffice
  have core : ∀ s : GState, InD (toB s.1).1 → (toB s.1).1.1 ≤ 1 / 2 → ∃ g : G2, InD (toB (g • s).1).1 ∧
      (toB (g • s).1).1.1 ≤ 1 / 2 ∧ 1 ≤ (toB (g • s).1).1.1 ^ 2 + (toB (g • s).1).1.2 ^ 2 := by
    intro s h hx
    have hy := toB_height s
    by_cases hn : 1 ≤ (toB s.1).1.1 ^ 2 + (toB s.1).1.2 ^ 2
    · exact ⟨1, by rwa [one_smul], by rwa [one_smul], by rwa [one_smul]⟩
    · push Not at hn
      obtain ⟨h1, h2, h3⟩ := h
      have hp := point_r2 s
      have hp1 := point_r1 (r2 • s)
      rw [hp] at hp1
      set x := (toB s.1).1.1
      set y := (toB s.1).1.2
      set n := x ^ 2 + y ^ 2 with hndef
      have hn0 : 0 < n := by positivity
      have hxn : x < n := by linarith
      have hsq : (x / n) ^ 2 + (y / n) ^ 2 = 1 / n := by
        rw [div_pow, div_pow, ← add_div, ← hndef]; field_simp
      have hn1 : 1 < 1 / n := by rw [lt_div_iff₀ hn0]; linarith
      have hx1 : x / n < 1 := by rwa [div_lt_one hn0]
      have hx0 : 0 < x / n := by positivity
      have hxx : x / n < 1 / n := by gcongr
      by_cases hx2 : x / n ≤ 1 / 2
      · refine ⟨r2, ?_, ?_, ?_⟩
        · rw [hp]; exact ⟨hx0, hx1, by simp only; rw [hsq]; linarith⟩
        · rw [hp]; exact hx2
        · rw [hp]; simp only; rw [hsq]; exact hn1.le
      · push Not at hx2
        refine ⟨r1 * r2, ?_, ?_, ?_⟩
        · rw [mk_smul, hp1]
          refine ⟨by simp only; linarith, by simp only; linarith, ?_⟩
          simp only
          have : (1 - x / n) ^ 2 + (y / n) ^ 2 - (1 - x / n) = 1 / n - x / n := by rw [← hsq]; ring
          rw [this]; linarith
        · rw [mk_smul, hp1]; simp only; linarith
        · rw [mk_smul, hp1]
          simp only
          have h5 : (1 - x / n) ^ 2 + (y / n) ^ 2 = 1 + (1 - 2 * x) / n := by
            have : (1 - x / n) ^ 2 + (y / n) ^ 2 = 1 - 2 * (x / n) + 1 / n := by rw [← hsq]; ring
            rw [this]; ring
          rw [h5]
          have : 0 ≤ (1 - 2 * x) / n := div_nonneg (by linarith) hn0.le
          linarith
  have fin : ∀ u : GState, InD (toB u.1).1 → (toB u.1).1.1 ≤ 1 / 2 →
      1 ≤ (toB u.1).1.1 ^ 2 + (toB u.1).1.2 ^ 2 → ∀ i, 0 ≤ wf i u.1 := by
    intro u h1 h2 h3 i
    have q := one_add_sq_pos u.1.2
    rw [wf_eq]
    refine mul_nonneg q.le ?_
    fin_cases i
    · exact h1.1.le
    · show 0 ≤ 1 - 2 * (toB u.1).1.1; linarith
    · show 0 ≤ (toB u.1).1.1 ^ 2 + (toB u.1).1.2 ^ 2 - 1; linarith
  by_cases hx : (toB s.1).1.1 ≤ 1 / 2
  · obtain ⟨g, h1, h2, h3⟩ := core s h hx
    exact ⟨g, h1, fin _ h1 h2 h3⟩
  · push Not at hx
    have hp := point_r1 s
    obtain ⟨k1, k2, k3⟩ := h
    have hD : InD (toB (r1 • s).1).1 := by
      rw [hp]
      refine ⟨by simp only; linarith, by simp only; linarith, ?_⟩
      simp only
      have : (1 - (toB s.1).1.1) ^ 2 + (toB s.1).1.2 ^ 2 - (1 - (toB s.1).1.1) =
          (toB s.1).1.1 ^ 2 + (toB s.1).1.2 ^ 2 - (toB s.1).1.1 := by ring
      rw [this]; exact k3
    obtain ⟨g, h1, h2, h3⟩ := core (r1 • s) hD (by rw [hp]; simp only; linarith)
    refine ⟨g * r1, ?_, ?_⟩
    · rw [mk_smul]; exact h1
    · rw [mk_smul]; exact fin _ h1 h2 h3

/-- A state at a point of the closed table is folded without moving its point. -/
theorem closed_fold (s : GState) (h : ∀ i, 0 ≤ wf i s.1) : (toB (fold s).1).1 = (toB s.1).1 := by
  by_cases hT : s ∈ TP
  · rw [fold_of_TP hT]
  · have h1 : ∃ i, ¬ Inw i s.1 := not_forall.1 hT
    obtain ⟨i, hi⟩ := h1
    rw [Inw, not_or, not_and, not_lt, not_lt] at hi
    have h0 : wf i s.1 = 0 := le_antisymm hi.1 (h i)
    have hA := lt_of_le_of_ne (hi.2 h0) (wA_ne s.2.1.1 i).symm
    have hj : ∀ j, j ≠ i → 0 < wf j s.1 := fun j hji =>
      lt_of_le_of_ne (h j) fun h => hji (wf_unique _ h.symm h0)
    obtain ⟨h2, h3⟩ := refl_TP h0 hj
    have hr : rr i • s ∈ TP := by
      intro j
      by_cases hji : j = i
      · subst hji
        obtain ⟨c, hc, hs⟩ := refl_slope s j
        refine Or.inr ⟨h2, ?_⟩
        rw [hs]; nlinarith
      · exact Or.inl (h3 j hji)
    rw [fold_eq hr, refl_point s h0]

/-- **Inside the ideal triangle the billiard is off the wall `x = 0`.** -/
theorem fold_D {s : GState} (h : InD (toB s.1).1) : 0 < (toB (fold s).1).1.1 := by
  obtain ⟨g, h1, h2⟩ := closed_D s h
  rw [← fold_smul g, closed_fold _ h2]
  exact h1.1

/-! ## 3. One crossing of the ideal triangle -/

/-- The time at which the geodesic from the wall `x = 0` meets the line `x = 1`. -/
def crossTime (s : GState) : ℝ :=
  Real.log (s.1.2 ^ 2 * (1 - s.1.1.1) / (s.1.1.2 - 1)) / 2

/-- **From the axis with `b > 1`: until `crossTime` the billiard is off the wall, and then it is on it, one epoch on.** -/
theorem cross {s : GState} (h : OnAxis s) (hb : 1 < s.1.1.2) :
    0 < crossTime s ∧ (∀ t, 0 < t → t < crossTime s → 0 < (toB (fold (gfl t s)).1).1.1) ∧
      toB (fold (gfl (crossTime s) s)).1 ∈ goodSec ∧
        secC (toB (fold (gfl (crossTime s) s)).1) = bklTwo s.1.1 := by
  obtain ⟨hx, ha, hb0, h1, h2, h3⟩ := h.facts
  have h0 : s.1.1.1 * s.1.2 ^ 2 + s.1.1.2 = 0 := h.1
  have hp := h.2
  set a := s.1.1.1 with hadef
  set b := s.1.1.2 with hbdef
  set p := s.1.2 with hpdef
  have hq : 0 < p ^ 2 := by positivity
  set R := p ^ 2 * (1 - a) / (b - 1) with hR
  have hb1 : 0 < b - 1 := by linarith
  have hR0 : 0 < R := by rw [hR]; exact div_pos (mul_pos hq (by linarith)) hb1
  have hR1 : 1 < R := by
    rw [hR, one_lt_div hb1]
    have : b = -a * p ^ 2 := by linarith
    nlinarith
  have hτ : crossTime s = Real.log R / 2 := rfl
  have hexp : ∀ t : ℝ, Real.exp (-t) ^ 2 = Real.exp (-(2 * t)) := fun t => by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hexpτ : Real.exp (-(crossTime s)) ^ 2 = R⁻¹ := by
    rw [hexp, hτ, show -(2 * (Real.log R / 2)) = -Real.log R by ring, Real.exp_neg, Real.exp_log hR0]
  refine ⟨by rw [hτ]; exact div_pos (Real.log_pos hR1) two_pos, ?_, ?_⟩
  · intro t ht0 ht1
    apply fold_D
    -- `Q = e^{-2t} p²` lies strictly between the two crossings
    have hE1 : Real.exp (-t) ^ 2 < 1 := by
      rw [hexp]; exact Real.exp_lt_one_iff.2 (by linarith)
    have hE2 : R⁻¹ < Real.exp (-t) ^ 2 := by
      rw [← hexpτ, hexp, hexp]; exact Real.exp_lt_exp.2 (by linarith)
    have hP : (gfl t s).1 = ((a, b), Real.exp (-t) * p) := rfl
    set P := Real.exp (-t) * p with hPdef
    have hP2 : P ^ 2 = Real.exp (-t) ^ 2 * p ^ 2 := by rw [hPdef]; ring
    have q := one_add_sq_pos P
    have hQ1 : P ^ 2 < p ^ 2 := by rw [hP2]; nlinarith
    have hQ2 : b - 1 < (1 - a) * P ^ 2 := by
      have h5 : R⁻¹ * p ^ 2 < P ^ 2 := by rw [hP2]; exact mul_lt_mul_of_pos_right hE2 hq
      have h6 : R⁻¹ * p ^ 2 = (b - 1) / (1 - a) := by
        have : (1 - a) ≠ 0 := by linarith
        rw [hR]; field_simp
      rw [h6, div_lt_iff₀ (by linarith)] at h5
      linarith
    have hx' : (toB (gfl t s).1).1.1 = (a * P ^ 2 + b) / (1 + P ^ 2) := by rw [hP]; rfl
    have hy' : (toB (gfl t s).1).1.2 = (b - a) * P / (1 + P ^ 2) := by rw [hP]; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hx']
      refine div_pos ?_ q
      nlinarith
    · rw [hx', div_lt_one q]; linarith
    · have e : (toB (gfl t s).1).1.1 ^ 2 + (toB (gfl t s).1).1.2 ^ 2 - (toB (gfl t s).1).1.1 =
          (a * (a - 1) * P ^ 2 + b * (b - 1)) / (1 + P ^ 2) := by
        rw [hx', hy']; field_simp; ring
      rw [e]
      refine div_pos ?_ q
      have h7 : 0 < a * (a - 1) := mul_pos_of_neg_of_neg ha (by linarith)
      have h8 : 0 < b * (b - 1) := mul_pos hb0 hb1
      have : 0 ≤ P ^ 2 := sq_nonneg P
      positivity
  · set u := tr (-1) • gfl (crossTime s) s with hu
    have hu1 : u.1 = ((a - 1, b - 1), Real.exp (-(crossTime s)) * p) := by
      show actC (tr (-1)) (gfl (crossTime s) s).1 = _
      have hP : (gfl (crossTime s) s).1 = ((a, b), Real.exp (-(crossTime s)) * p) := rfl
      rw [hP]
      simp [actC, mob, den, en, sg, tr, Matrix.det_fin_two]
      constructor <;> ring
    have hax : OnAxis u := by
      constructor
      · rw [hu1]
        show (a - 1) * (Real.exp (-(crossTime s)) * p) ^ 2 + (b - 1) = 0
        rw [mul_pow, hexpτ, hR]
        have : (1 - a) ≠ 0 := by linarith
        field_simp
        ring
      · rw [hu1]; exact mul_pos (Real.exp_pos _) hp
    have hf := fold_axis hax
    rw [hu, fold_smul, ← hu] at hf
    refine ⟨hf.1, hf.2.trans ?_⟩
    rw [hu1]
    have hb2 : b ≠ 2 := s.2.1.2.1.ne_ofNat 2
    show cn (a - 1, b - 1) = bklTwo (a, b)
    unfold cn
    rcases lt_or_gt_of_ne hb2 with h4 | h4
    · rw [if_neg (by show ¬1 < b - 1; linarith), bklTwo_of_lt h4]
    · rw [if_pos (by show 1 < b - 1; linarith), bklTwo_of_le (show 2 ≤ b from h4.le)]

/-! ## 4. The return map -/

/-- The first return time to `wallSec`. -/
def returnTime (z : BState) : ℝ := sInf {t | 0 < t ∧ billiardFlow t z ∈ wallSec}

/-- **The return map of the billiard flow to the wall `x = 0`.** -/
def returnMap (z : BState) : BState := billiardFlow (returnTime z) z

theorem axis_of_sec {s : GState} (h : toB s.1 ∈ wallSec) : OnAxis s := by
  refine ⟨?_, h.2⟩
  have : (toB s.1).1.1 = 0 := h.1.1
  rw [wf_zero, this, mul_zero]

/-- A generic state of the wall is the fold of a state on the axis with `b > 1`, whose endpoints are its coordinates. -/
theorem sec_lift {s : GState} (hT : s ∈ TP) (h : toB s.1 ∈ wallSec) :
    ∃ u : GState, OnAxis u ∧ 1 < u.1.1.2 ∧ u.1.1 = secC (toB s.1) ∧ ∀ t, fold (gfl t u) = fold (gfl t s) := by
  have hax := axis_of_sec h
  have hs := (hax.sec h.1.2).2.2
  have hb1 : s.1.1.2 ≠ 1 := s.2.1.2.1.ne_one
  rcases lt_or_gt_of_ne hb1 with hb | hb
  · obtain ⟨h1, h2, _⟩ := r2_axis hax
    refine ⟨r2 • s, h1, ?_, ?_, fun t => by rw [← smul_gfl, fold_smul]⟩
    · rw [h2]; exact (one_lt_inv₀ hax.facts.2.2.1).2 hb
    · rw [hs, h2, cn, if_neg (not_lt.2 hb.le)]
  · exact ⟨s, hax, hb, by rw [hs, cn, if_pos hb], fun _ => rfl⟩

/-- **The return map is the two-sided epoch map.** For a generic state `z` leaving the wall `x = 0`: the flow is off the
wall until `returnTime z > 0`, it is on it again then, in a generic state, and `secC (returnMap z) = bklTwo (secC z)`. -/
theorem returnMap_conj {z : BState} (hz : z ∈ goodSec) :
    0 < returnTime z ∧ (∀ t, 0 < t → t < returnTime z → billiardFlow t z ∉ wallSec) ∧ returnMap z ∈ goodSec ∧
      secC (returnMap z) = bklTwo (secC z) := by
  obtain ⟨hw, s, hT, rfl⟩ := hz
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ := sec_lift hT hw
  obtain ⟨c1, c2, c3, c4⟩ := cross hu1 hu2
  have hflow : ∀ t, billiardFlow t (toB s.1) = toB (fold (gfl t u)).1 := fun t => by
    rw [billiardFlow_toB t hT, bfl, hu4]
  have hoff : ∀ t, 0 < t → t < crossTime u → billiardFlow t (toB s.1) ∉ wallSec := by
    intro t h1 h2 h3
    have h4 := c2 t h1 h2
    rw [hflow] at h3
    exact h4.ne' h3.1.1
  have hon : billiardFlow (crossTime u) (toB s.1) ∈ wallSec := by rw [hflow]; exact c3.1
  have hret : returnTime (toB s.1) = crossTime u := by
    refine le_antisymm (csInf_le ⟨0, fun t ht => ht.1.le⟩ ⟨c1, hon⟩) (le_csInf ⟨_, c1, hon⟩ fun t ht => ?_)
    by_contra hcon
    exact hoff t ht.1 (not_le.1 hcon) ht.2
  unfold returnMap
  rw [hret, hflow]
  exact ⟨c1, hoff, c3, by rw [c4, hu3]⟩

/-- **`secC` is a bijection of the generic states of the wall with the generic pairs `a < 0`, `b > 1`.** -/
theorem secC_bijOn : BijOn secC goodSec goodEp := by
  refine ⟨?_, ?_, ?_⟩
  · rintro z ⟨hw, s, hT, rfl⟩
    obtain ⟨u, hu1, hu2, hu3, _⟩ := sec_lift hT hw
    rw [← hu3]
    exact ⟨⟨hu1.facts.2.1, hu2⟩, u.2.1⟩
  · rintro z ⟨hw, s, hT, rfl⟩ z' ⟨hw', s', hT', rfl⟩ he
    -- the product of the coordinates tells whether they were inverted
    have key : ∀ s s' : GState, OnAxis s → OnAxis s' → 1 < (toB s.1).1.2 → 1 < (toB s'.1).1.2 → s.1.1 = s'.1.1 →
        s = s' := by
      intro s s' h h' _ _ hab
      have h0 : s.1.1.1 * s.1.2 ^ 2 + s.1.1.2 = 0 := h.1
      have h0' : s'.1.1.1 * s'.1.2 ^ 2 + s'.1.1.2 = 0 := h'.1
      rw [← hab] at h0'
      have ha := h.facts.2.1
      have h1 : s.1.2 ^ 2 = s'.1.2 ^ 2 := mul_left_cancel₀ ha.ne (by linarith)
      have h2 := (pow_left_inj₀ h.2.le h'.2.le two_ne_zero).1 h1
      exact Subtype.ext (Prod.ext hab h2)
    have hax := axis_of_sec hw
    have hax' := axis_of_sec hw'
    have hy : 1 < (toB s.1).1.2 := hw.1.2
    have hy' : 1 < (toB s'.1).1.2 := hw'.1.2
    rw [(hax.sec hy).2.2, (hax'.sec hy').2.2] at he
    have p1 : s.1.1.1 * s.1.1.2 < -1 := by have := hax.facts.2.2.2.2.2; nlinarith
    have p2 : s'.1.1.1 * s'.1.1.2 < -1 := by have := hax'.facts.2.2.2.2.2; nlinarith
    have inv_gt : ∀ x : ℝ, x < -1 → -1 < x⁻¹ := by
      intro x hx
      have : (-x)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      rw [inv_neg] at this; linarith
    unfold cn at he
    split_ifs at he with c1 c2 c2
    · rw [key s s' hax hax' hy hy' he]
    · exfalso
      have e1 : s.1.1.1 = s'.1.1.1⁻¹ := congrArg Prod.fst he
      have e2 : s.1.1.2 = s'.1.1.2⁻¹ := congrArg Prod.snd he
      rw [e1, e2, ← mul_inv] at p1
      linarith [inv_gt _ p2]
    · exfalso
      have e1 : s.1.1.1⁻¹ = s'.1.1.1 := congrArg Prod.fst he
      have e2 : s.1.1.2⁻¹ = s'.1.1.2 := congrArg Prod.snd he
      rw [← e1, ← e2, ← mul_inv] at p2
      linarith [inv_gt _ p1]
    · have e1 : s.1.1.1⁻¹ = s'.1.1.1⁻¹ := congrArg Prod.fst he
      have e2 : s.1.1.2⁻¹ = s'.1.1.2⁻¹ := congrArg Prod.snd he
      rw [key s s' hax hax' hy hy' (Prod.ext (inv_injective e1) (inv_injective e2))]
  · rintro z ⟨⟨ha, hb⟩, hg⟩
    have ha' : z.1 < 0 := ha
    have hb' : 1 < z.2 := hb
    have hr : 0 < z.2 / -z.1 := div_pos (by linarith) (by linarith)
    have hsq : Real.sqrt (z.2 / -z.1) ^ 2 = z.2 / -z.1 := Real.sq_sqrt hr.le
    have hs0 := Real.sqrt_pos.2 hr
    set s : GState := ⟨(z, Real.sqrt (z.2 / -z.1)), hg, mul_pos hs0 (by show 0 < z.2 - z.1; linarith)⟩ with hs
    have hax : OnAxis s := by
      refine ⟨?_, hs0⟩
      show z.1 * Real.sqrt (z.2 / -z.1) ^ 2 + z.2 = 0
      rw [hsq]
      have := ha'.ne
      field_simp
      ring
    obtain ⟨h1, h2⟩ := fold_axis hax
    refine ⟨_, h1, h2.trans ?_⟩
    show cn z = z
    rw [cn, if_pos hb']

theorem bklTwo_good {z : ℝ × ℝ} (h : z ∈ goodEp) : bklTwo z ∈ goodEp := by
  refine ⟨(bklTwo_maps ⟨h.1, h.2.1, h.2.2.1⟩).1, ?_⟩
  rcases le_or_gt 2 z.2 with hb | hb
  · have := h.2.mob (tr (-1))
    rw [mob_tr, mob_tr] at this
    rw [bklTwo_of_le hb]
    simpa [sub_eq_add_neg] using this
  · have := h.2.mob (eg 1)
    rw [mob_eg, mob_eg] at this
    rw [bklTwo_of_lt hb]
    simpa using this

theorem bklBack_good {z : ℝ × ℝ} (h : z ∈ goodEp) : bklBack z ∈ goodEp := by
  refine ⟨(bklBack_maps ⟨h.1, h.2.1, h.2.2.1⟩).1, ?_⟩
  unfold bklBack
  split_ifs with ha
  · have := h.2.mob (tr 1)
    rw [mob_tr, mob_tr] at this
    simpa using this
  · have := (h.2.mob r2).mob (tr 1)
    simp only [mob_tr, mob_r2] at this
    simpa using this

/-- `bklTwo` is a bijection of the generic pairs. -/
theorem bklTwo_bijOn_good : BijOn bklTwo goodEp goodEp :=
  ⟨fun _ h => bklTwo_good h,
    fun x hx y hy h => bklTwo_bijOn.injOn ⟨hx.1, hx.2.1, hx.2.2.1⟩ ⟨hy.1, hy.2.1, hy.2.2.1⟩ h,
    fun z hz => ⟨bklBack z, bklBack_good hz, bklTwo_bklBack ⟨hz.1, hz.2.1, hz.2.2.1⟩⟩⟩

/-- **The conjugacy**: `returnMap` is a bijection of the generic states of the wall `x = 0`, `bklTwo` one of the generic
pairs, `secC` one between them, and `secC ∘ returnMap = bklTwo ∘ secC`. -/
theorem returnMap_conjugate : BijOn returnMap goodSec goodSec ∧ BijOn bklTwo goodEp goodEp ∧
    BijOn secC goodSec goodEp ∧ ∀ z ∈ goodSec, secC (returnMap z) = bklTwo (secC z) := by
  have hm : MapsTo returnMap goodSec goodSec := fun _ h => (returnMap_conj h).2.2.1
  have hc : ∀ z ∈ goodSec, secC (returnMap z) = bklTwo (secC z) := fun _ h => (returnMap_conj h).2.2.2
  refine ⟨⟨hm, fun x hx y hy h => ?_, fun z hz => ?_⟩, bklTwo_bijOn_good, secC_bijOn, hc⟩
  · refine secC_bijOn.injOn hx hy (bklTwo_bijOn_good.injOn (secC_bijOn.mapsTo hx) (secC_bijOn.mapsTo hy) ?_)
    rw [← hc x hx, ← hc y hy, h]
  · obtain ⟨w, hw, hw2⟩ := bklTwo_bijOn_good.surjOn (secC_bijOn.mapsTo hz)
    obtain ⟨y, hy, hy2⟩ := secC_bijOn.surjOn hw
    exact ⟨y, hy, secC_bijOn.injOn (hm hy) hz (by rw [hc y hy, hy2, hw2])⟩

/-- The Kasner parameter of the wall state moves by `bkl` from one return to the next. -/
theorem returnMap_bkl {z : BState} (hz : z ∈ goodSec) : (secC (returnMap z)).2 = bkl (secC z).2 := by
  rw [(returnMap_conj hz).2.2.2, bklTwo_snd]

end RH.GravityLaw.GaussErgodic
