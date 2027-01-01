import Vendor.Whole.Dec30.WaysJoins.LightEinstein
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# One free constant between the matter and `Λ`, and a source without trace fixes it

**In plain words.** Einstein's equation says: curvature, plus a number times the metric, is the matter. Let that number change from place to place. Then what the matter gains or loses at a place is the slope of the number. So the number is the same everywhere exactly when
the matter is kept. For one given space the bookkeeping between matter and number is then free in one way only: move one constant from one to the other. If the matter has no trace, as light has none, even that is gone: the number is read from the curvature.

On an open set of `ℝⁿ`, for a `C³` metric of any signs:

* **`exchange`**: if `G + l(x) g = κ T`, then `κ ∇·T = ∂l`.
* **`constant_iff`**: on a connected set, `κ ≠ 0`: `l` is one constant exactly when `∇·T = 0`.
* **`one_constant`**: if `T₁` with `Λ₁` solves the equation, the other kept sources for the same metric are `κ T₂ = κ T₁ + c g` with `Λ₂ = Λ₁ + c`, for one constant `c`, and all of these are.
* **`trace_reads`**: `(n − 2) R = 2 n l − 2 κ tr T`. So for `tr T = 0`, `n ≥ 3`: `l = (n − 2) R/2n`, in four dimensions `R/4`.
* **`kept_iff_curvature`**: a source without trace is kept exactly when the scalar curvature is the same everywhere.
* **`traceless_iff`**: **a metric has a source without trace exactly when its scalar curvature is one number `R₀`**; and then the source and `Λ` are both read from it: `Λ = (n − 2) R₀/2n`, `κ T = Ric − (R₀/n) g` (`traceless_unique`).
* **`light_reads`**: with light only: if every ray bends by the load, the load is kept and has no trace, then `Λ = R/4`.

**What the tree had**, used by name: `contracted_bianchi`, `covDiv_einstein`, `schur` (the case `T = 0`), `source_conserved` (a constant `Λ` gives a kept source, one half of `constant_iff`), `einstein_from_light` (a kept source gives some constant). The exchange identity, the
count of the freedom and the trace were not here. `exchange` and `constant_iff` are in `Derivations/FixedLambda.lean` of github.com/emad-ii/physics, in four dimensions; the one constant and the trace that fixes it are said in words in its `Musings.md`; `traceless_iff` is not there.

**Triviality check.** `one_constant` is two subtractions after `constant_iff`. `traceless_iff` is a condition on the metric alone: most metrics fail it, and each of the two halves of it uses the contracted Bianchi identity or the trace.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneConstant

open scoped BigOperators Matrix Topology ContDiff
open RH.GravityLaw RH.GravityLaw.Covariance RH.GravityLaw.Identities

variable {n : ℕ} {g T : MetricField n} {V : Set (Coord n)} {κ : ℝ}

/-- Einstein's equation with a number `l` that may change from place to place. For a constant `l` it is `EinsteinEquation`. -/
def Varying (g : MetricField n) (l : Coord n → ℝ) (κ : ℝ) (T : MetricField n) (V : Set (Coord n)) : Prop :=
  ∀ p ∈ V, ∀ k j, einsteinTensor g k j p + l p * g p k j = κ * T p k j

/-- The source is kept: `∇·T = 0`. -/
def Kept (g T : MetricField n) (V : Set (Coord n)) : Prop := ∀ p ∈ V, ∀ j, covDiv g T j p = 0

/-- The trace `g^{kj} T_{kj}`. -/
def tr (g T : MetricField n) (p : Coord n) : ℝ := ∑ k, ∑ j, inverseMetric g p k j * T p k j

theorem covDiv_smul (g T : MetricField n) (κ : ℝ) (j : Fin n) (p : Coord n) : covDiv g (fun q => κ • T q) j p = κ * covDiv g T j p := by
  simp only [covDiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have e : covDeriv g (fun q => κ • T q) i k j p = κ * covDeriv g T i k j p := by
    simp only [covDeriv, Matrix.smul_apply, smul_eq_mul]
    rw [Calculus.coordPartial_const_mul]
    simp only [mul_sub, Finset.mul_sum]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun s _ => by ring
    · exact Finset.sum_congr rfl fun s _ => by ring
  rw [e]; ring

/-- **What the matter gains is the slope of the number**: `κ ∇·T = ∂l`. -/
theorem exchange (hV : IsOpen V) (hg : IsMetricOn g V) (h3 : ∀ q ∈ V, SmoothM 3 g q) (hT : ∀ q ∈ V, DiffM T q) {l : Coord n → ℝ} (h : Varying g l κ T V) {q : Coord n} (hq : q ∈ V) (m : Fin n) :
    DifferentiableAt ℝ l q ∧ κ * covDiv g T m q = coordPartial m l q := by
  have inv : ∀ r ∈ V, (g r)⁻¹ * g r = 1 := fun r hr => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hg.nondeg r hr))
  have mix : ∀ r ∈ V, (g r)⁻¹ * (κ • T r) - l r • (1 : Matrix (Fin n) (Fin n) ℝ) = (g r)⁻¹ * einsteinM g r := fun r hr => by
    have e : κ • T r = einsteinM g r + l r • g r := by
      ext k j; have := h r hr k j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, einsteinM, Matrix.of_apply]; linarith
    rw [e, Matrix.mul_add, Matrix.mul_smul, inv r hr, add_sub_cancel_right]
  have hi : DiffM (fun r => (g r)⁻¹) q := ((hg.smooth q hq).inv (hg.nondeg q hq)).diffM (by norm_num)
  have hκ : DiffM (fun r => κ • T r) q := fun a b => ((hT q hq) a b).const_mul κ
  have dP : DiffM (fun r => (g r)⁻¹ * (κ • T r)) q := hi.mul hκ
  have dE : DiffM (fun r => (g r)⁻¹ * einsteinM g r) q := hi.mul (diffM_einsteinM hV hg hq (h3 q hq))
  have dl : DifferentiableAt ℝ l q := by
    refine ((dP m m).sub (dE m m)).congr_of_eventuallyEq (Filter.eventually_of_mem (hV.mem_nhds hq) fun r hr => ?_)
    show l r = ((g r)⁻¹ * (κ • T r)) m m - ((g r)⁻¹ * einsteinM g r) m m
    rw [← mix r hr]; simp
  refine ⟨dl, ?_⟩
  have d1 : DiffM (fun r => l r • (1 : Matrix (Fin n) (Fin n) ℝ)) q := fun a b => dl.mul_const _
  have s := mixedDiv_congr (g := g) (P := fun r => (g r)⁻¹ * (κ • T r) - l r • (1 : Matrix (Fin n) (Fin n) ℝ)) (Filter.eventually_of_mem (hV.mem_nhds hq) mix) m
  rw [mixedDiv_sub dP d1, mixedDiv_smul_one, ← covDiv_eq_mixedDiv hV hg hq hκ, ← covDiv_eq_mixedDiv hV hg hq (diffM_einsteinM hV hg hq (h3 q hq)), covDiv_einstein hV hg hq (h3 q hq), covDiv_smul] at s
  linarith

theorem const_of_partial (hV : IsOpen V) (hc : IsPreconnected V) {f : Coord n → ℝ} (hd : ∀ q ∈ V, DifferentiableAt ℝ f q) (hz : ∀ q ∈ V, ∀ m, coordPartial m f q = 0) : ∃ c, ∀ q ∈ V, f q = c :=
  hV.exists_is_const_of_fderiv_eq_zero (𝕜 := ℝ) hc (fun q hq => (hd q hq).differentiableWithinAt) fun q hq => by
    ext v; rw [fderiv_vec f q v]; simp [hz q hq]

/-- **The number is one constant exactly when the matter is kept.** -/
theorem constant_iff [NeZero n] (hV : IsOpen V) (hc : IsPreconnected V) (hg : IsMetricOn g V) (h3 : ∀ q ∈ V, SmoothM 3 g q) (hT : ∀ q ∈ V, DiffM T q) (hκ : κ ≠ 0) {l : Coord n → ℝ} (h : Varying g l κ T V) :
    (∃ c, ∀ q ∈ V, l q = c) ↔ Kept g T V := by
  constructor
  · rintro ⟨c, hl⟩ q hq j
    have e := (exchange hV hg h3 hT h hq j).2
    rw [Calculus.coordPartial_congr (Filter.eventually_of_mem (hV.mem_nhds hq) hl) j, Calculus.coordPartial_const] at e
    exact (mul_eq_zero.1 e).resolve_left hκ
  · intro hk
    exact const_of_partial hV hc (fun q hq => (exchange hV hg h3 hT h hq 0).1) fun q hq m => by rw [← (exchange hV hg h3 hT h hq m).2, hk q hq m, mul_zero]

/-- **One free constant.** If `T₁` with `Λ₁` solves Einstein's equation on a connected set, then `T₂` with the number `l₂` solves it for the same metric and is kept exactly when, for one constant `c`, `l₂ = Λ₁ + c` and `κ T₂ = κ T₁ + c g`. -/
theorem one_constant [NeZero n] (hV : IsOpen V) (hc : IsPreconnected V) (hg : IsMetricOn g V) (h3 : ∀ q ∈ V, SmoothM 3 g q) (hκ : κ ≠ 0) {T₁ T₂ : MetricField n} {Λ₁ : ℝ} (h₁ : EinsteinEquation g Λ₁ κ T₁ V)
    (hT : ∀ q ∈ V, DiffM T₂ q) (l₂ : Coord n → ℝ) :
    (Varying g l₂ κ T₂ V ∧ Kept g T₂ V) ↔ ∃ c : ℝ, (∀ q ∈ V, l₂ q = Λ₁ + c) ∧ ∀ q ∈ V, κ • T₂ q = κ • T₁ q + c • g q := by
  constructor
  · rintro ⟨h2, hk⟩
    obtain ⟨c, hl⟩ := (constant_iff hV hc hg h3 hT hκ h2).2 hk
    refine ⟨c - Λ₁, fun q hq => by rw [hl q hq]; ring, fun q hq => ?_⟩
    ext k j
    have a := h₁ q hq k j
    have b := h2 q hq k j
    rw [hl q hq] at b
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; linarith
  · rintro ⟨c, hl, e⟩
    have h2 : Varying g l₂ κ T₂ V := fun q hq k j => by
      have a := h₁ q hq k j
      have b := congrFun (congrFun (e q hq) k) j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at b
      rw [hl q hq, b]; linarith
    exact ⟨h2, (constant_iff hV hc hg h3 hT hκ h2).1 ⟨_, hl⟩⟩

/-! ## The trace -/

theorem tr_metric (hg : IsMetricOn g V) {q : Coord n} (hq : q ∈ V) : tr g g q = n := by
  have e : ∀ k, ∑ j, inverseMetric g q k j * g q k j = ((g q)⁻¹ * g q) k k := fun k => by
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ => by rw [(hg.symm q hq).apply j k]; rfl
  simp only [tr, e, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hg.nondeg q hq))]
  simp

/-- The trace of a sum, at one point. -/
theorem tr_comb (g : MetricField n) {S A B : MetricField n} {q : Coord n} {a b : ℝ} (h : S q = a • A q + b • B q) : tr g S q = a * tr g A q + b * tr g B q := by
  simp only [tr, h, Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

theorem tr_ricM (g : MetricField n) (q : Coord n) : tr g (ricM g) q = scalarCurvature g q := rfl

/-- **The trace of Einstein's equation.** -/
theorem trace_reads (hg : IsMetricOn g V) {l : Coord n → ℝ} (h : Varying g l κ T V) {q : Coord n} (hq : q ∈ V) :
    ((n : ℝ) - 2) * scalarCurvature g q = 2 * n * l q - 2 * κ * tr g T q := by
  have e : κ • T q = (1 : ℝ) • ricM g q + (l q - 1 / 2 * scalarCurvature g q) • g q := by
    ext k j
    have a := h q hq k j
    simp only [einsteinTensor] at a
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ricM, Matrix.of_apply]; linarith
  have e1 := tr_comb g (S := fun r => κ • T r) (A := ricM g) (B := g) e
  have e2 := tr_comb g (S := fun r => κ • T r) (A := T) (B := T) (q := q) (a := κ) (b := 0) (by simp)
  rw [tr_ricM, tr_metric hg hq] at e1
  linarith

/-- **Without a trace the number is read from the curvature**: `l = (n − 2) R/2n`. -/
theorem number_read (hn : 3 ≤ n) (hg : IsMetricOn g V) {l : Coord n → ℝ} (h : Varying g l κ T V) {q : Coord n} (hq : q ∈ V) (h0 : tr g T q = 0) :
    l q = ((n : ℝ) - 2) / (2 * n) * scalarCurvature g q := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have a := trace_reads hg h hq
  rw [h0] at a
  field_simp; linarith

/-- **A source without trace is kept exactly when the scalar curvature is the same everywhere.** -/
theorem kept_iff_curvature (hn : 3 ≤ n) (hV : IsOpen V) (hc : IsPreconnected V) (hg : IsMetricOn g V) (h3 : ∀ q ∈ V, SmoothM 3 g q) (hT : ∀ q ∈ V, DiffM T q) (hκ : κ ≠ 0) {l : Coord n → ℝ}
    (h : Varying g l κ T V) (h0 : ∀ q ∈ V, tr g T q = 0) : Kept g T V ↔ ∃ R₀, ∀ q ∈ V, scalarCurvature g q = R₀ := by
  have : NeZero n := ⟨by omega⟩
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  rw [← constant_iff hV hc hg h3 hT hκ h]
  constructor
  · rintro ⟨c, hl⟩
    refine ⟨2 * n * c / (n - 2), fun q hq => ?_⟩
    rw [← hl q hq, number_read hn hg h hq (h0 q hq)]; field_simp
  · rintro ⟨R₀, hR⟩
    exact ⟨((n : ℝ) - 2) / (2 * n) * R₀, fun q hq => by rw [number_read hn hg h hq (h0 q hq), hR q hq]⟩

/-- **The source and `Λ` are both read from the metric**: `κ T = Ric − (R/n) g`. -/
theorem traceless_unique (hn : 3 ≤ n) (hg : IsMetricOn g V) {l : Coord n → ℝ} (h : Varying g l κ T V) {q : Coord n} (hq : q ∈ V) (h0 : tr g T q = 0) :
    κ • T q = ricM g q - (scalarCurvature g q / n) • g q := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  ext k j
  have a := h q hq k j
  rw [number_read hn hg h hq h0] at a
  simp only [einsteinTensor] at a
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ricM, Matrix.of_apply]
  rw [← a]; field_simp; ring

/-- **Which spaces light can fill.** In dimension at least three a metric solves Einstein's equation with some constant `Λ` and some source without trace exactly when its scalar curvature is one number; `Λ` is then `(n − 2)/2n` of that number. -/
theorem traceless_iff (hn : 3 ≤ n) (hV : IsOpen V) (hg : IsMetricOn g V) (h3 : ∀ q ∈ V, SmoothM 3 g q) (hκ : κ ≠ 0) (Λ : ℝ) :
    (∃ T : MetricField n, (∀ q ∈ V, DiffM T q) ∧ (∀ q ∈ V, tr g T q = 0) ∧ EinsteinEquation g Λ κ T V) ↔ ∀ q ∈ V, scalarCurvature g q = 2 * n * Λ / (n - 2) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  constructor
  · rintro ⟨T, -, h0, h⟩ q hq
    have a := trace_reads (l := fun _ => Λ) hg h hq
    rw [h0 q hq] at a
    rw [eq_div_iff h2]; linarith
  · intro hR
    refine ⟨fun q => κ⁻¹ • (ricM g q - (scalarCurvature g q * (n : ℝ)⁻¹) • g q), fun q hq a b => ?_, fun q hq => ?_, fun q hq k j => ?_⟩
    · exact ((diffM_ricM hg hq (h3 q hq) a b).sub (((differentiableAt_scalarCurvature hV hg hq (h3 q hq)).mul_const (n : ℝ)⁻¹).mul ((hg.smooth q hq).diffM (by norm_num) a b))).const_mul κ⁻¹
    · rw [tr_comb g (A := ricM g) (B := g) (a := κ⁻¹) (b := -(κ⁻¹ * (scalarCurvature g q * (n : ℝ)⁻¹))) (by rw [smul_sub, smul_smul, neg_smul, sub_eq_add_neg]), tr_ricM, tr_metric hg hq]
      field_simp; ring
    · simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ricM, Matrix.of_apply, einsteinTensor]
      rw [mul_inv_cancel_left₀ hκ, hR q hq]; field_simp; ring

/-- **Light alone reads `Λ`.** In space-time, for a load without trace: every ray bends by the load and the load is kept, exactly if Einstein's equation holds with a constant that is a quarter of the curvature at every point. -/
theorem light_reads {g T : MetricField 4} {V : Set (Coord 4)} {κ : ℝ} (hV : IsOpen V) (hc : IsPreconnected V) (hg : IsMetricOn g V) (h3 : ∀ q ∈ V, SmoothM 3 g q) (hL : ∀ q ∈ V, IsLorentzianAt g q) (hT : ∀ q ∈ V, DiffM T q)
    (hTs : ∀ q ∈ V, (T q).IsSymm) (hκ : κ ≠ 0) (h0 : ∀ q ∈ V, tr g T q = 0) :
    (Kept g T V ∧ ∀ q ∈ V, ∀ k, RH.WaysJoins.form (g q) k k = 0 → RH.WaysJoins.form (ricM g q) k k = κ * RH.WaysJoins.form (T q) k k) ↔
      ∃ Λ : ℝ, EinsteinEquation g Λ κ T V ∧ ∀ q ∈ V, Λ = scalarCurvature g q / 4 := by
  refine (RH.WaysJoins.einstein_from_light hV hc hg h3 hL hT hTs hκ).trans (exists_congr fun Λ => ⟨fun h => ⟨h, fun q hq => ?_⟩, fun h => h.1⟩)
  have := number_read (l := fun _ => Λ) (by norm_num) hg h hq (h0 q hq)
  rw [this]; norm_num; ring

end RH.OneConstant

#print axioms RH.OneConstant.exchange
#print axioms RH.OneConstant.constant_iff
#print axioms RH.OneConstant.one_constant
#print axioms RH.OneConstant.trace_reads
#print axioms RH.OneConstant.kept_iff_curvature
#print axioms RH.OneConstant.traceless_unique
#print axioms RH.OneConstant.traceless_iff
#print axioms RH.OneConstant.light_reads
