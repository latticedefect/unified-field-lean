import Vendor.Whole.Dec21.MyersPerryHole.OneWay
import Vendor.Whole.Dec21.MyersPerryHole.Outgoing
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The equal-spin Myers–Perry black hole in every even dimension

`mp m μ a J` on `dom a`, in dimension `d = 2m + 4` with `m + 1` equal spins `a` and mass parameter `μ`.

* `region_eq`: **the black-hole region is `{r ≤ r₊}`**, `r₊` the largest zero of `(r² + a²)^{m+1} − μ r`; `horizon_eq`: its
  boundary in the spacetime, the event horizon, is `{r = r₊}`.
* `mp_isVacuumBlackHole`: with such an `r₊` the spacetime is a vacuum black hole (`IsVacuumBlackHole`).
* `blackHole_iff`: **for `μ, a > 0` there is a black hole exactly when `μ ≥ muExt m a`**, the extremal mass parameter.
* `extremal_region`: at `μ = muExt m a` the horizon is at `rExt m a = a/√(d − 3)`; `golden_iff`: that ratio is
  `1/(φ + φ⁻¹)` exactly for `d = 8`.

On the proof path: the spacetime of the thesis's cell (`RH.MPHole.cell_isVacuumBlackHole`).
-/

set_option autoImplicit false

namespace RH.MPHole

open Set Filter Topology Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ} {μ a : ℝ} {J : Matrix n n ℝ}

/-! ## 1. The black-hole region and the event horizon -/

/-- The point of radius `r` on the axis of rotation: `t = 0`, `z = r`, `w = 0`. -/
def axisPt (r : ℝ) : Ix n → ℝ := Sum.elim (fun i => if i = 1 then r else 0) fun _ => 0

theorem rr_axisPt {r : ℝ} (hr : 0 < r) : rr a (axisPt (n := n) r) = r := by
  refine rr_unique hr ?_
  simp [axisPt]

theorem axisPt_mem {r : ℝ} (hr : 0 < r) : axisPt (n := n) r ∈ dom a := by
  show 0 < rr a (axisPt (n := n) r)
  rw [rr_axisPt hr]; exact hr

/-- **The black-hole region of the equal-spin hole is `{r ≤ r₊}`**, `r₊` the largest zero of the horizon function. -/
theorem region_eq (hJ : IsRot J) (hμ : 0 ≤ μ) {rp : ℝ} (hrp : 0 < rp) (h0 : XX m μ a rp = 0)
    (hout : ∀ r, rp < r → 0 < XX m μ a r) :
    blackHoleRegion (mp m μ a J) (dom a) = {x | x ∈ dom a ∧ rr a x ≤ rp} := by
  ext p
  constructor
  · rintro ⟨hp, R, hR⟩
    refine ⟨hp, ?_⟩
    by_contra hcon
    push Not at hcon
    have hle : rr a p ≤ rr a p + |R| + 1 := by linarith [abs_nonneg R]
    obtain ⟨q, hq, hqr⟩ := escapes (m := m) hp (fun s hs => hout s (hcon.trans_le hs)) hJ hμ hle
    have hqd : q ∈ dom a := by
      obtain ⟨γ, w, T, hT, hγ, -, rfl⟩ := hq
      exact hγ.mem T ⟨hT, le_rfl⟩
    have h1 := hR q hq
    rw [spaceSq_eq hqd, hqr] at h1
    have h2 : 0 ≤ a ^ 2 * (1 - cc a q ^ 2) := mul_nonneg (sq_nonneg a) (sub_nonneg.2 (cc_sq_le hqd))
    have h3 : 0 < rr a p := hp
    nlinarith [abs_nonneg R, le_abs_self R]
  · rintro ⟨hp, hr⟩
    refine ⟨hp, rp ^ 2 + a ^ 2, ?_⟩
    rintro q ⟨γ, w, T, hT, hγ, rfl, rfl⟩
    have h1 := trapped hJ hμ hrp h0 hγ hr T ⟨hT, le_rfl⟩
    have hqd := hγ.mem T ⟨hT, le_rfl⟩
    rw [spaceSq_eq hqd]
    have h2 : 0 < rr a (γ T) := hqd
    nlinarith [sq_nonneg (a * cc a (γ T))]

/-- `r` has no critical point in the spacetime. -/
theorem Dr_ne (hJ : IsRot J) {x : Ix n → ℝ} (hx : x ∈ dom a) : lform (Dr a x) ≠ 0 := by
  intro h
  have h1 : ∀ α, Dr a x α = 0 := fun α => by rw [← lform_single (Dr a x) α, h]; simp
  have h2 := sum_kk_dr hJ hx
  simp [h1] at h2

/-- **The event horizon is `{r = r₊}`**: the boundary, inside the spacetime, of the black-hole region. -/
theorem horizon_eq (hJ : IsRot J) (hμ : 0 ≤ μ) {rp : ℝ} (hrp : 0 < rp) (h0 : XX m μ a rp = 0)
    (hout : ∀ r, rp < r → 0 < XX m μ a r) :
    frontier (blackHoleRegion (mp m μ a J) (dom a)) ∩ dom a = {x | x ∈ dom a ∧ rr a x = rp} := by
  rw [region_eq hJ hμ hrp h0 hout]
  have ho : IsOpen (dom (n := n) a) := isOpen_dom
  ext x
  constructor
  · rintro ⟨⟨hcl, hint⟩, hx⟩
    refine ⟨hx, ?_⟩
    rcases lt_trichotomy (rr a x) rp with h | h | h
    · refine absurd (mem_interior_iff_mem_nhds.2 ?_) hint
      filter_upwards [ho.mem_nhds hx, (isOpen_lt continuous_rr continuous_const).mem_nhds h] with y hy hy'
      exact ⟨hy, le_of_lt hy'⟩
    · exact h
    · have hnh : {y : Ix n → ℝ | rp < rr a y} ∈ 𝓝 x := (isOpen_lt continuous_const continuous_rr).mem_nhds h
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hcl _ hnh
      exact absurd hy'.2 (not_le.2 hy)
  · rintro ⟨hx, hr⟩
    refine ⟨⟨subset_closure ⟨hx, hr.le⟩, fun hint => ?_⟩, hx⟩
    have hmax : IsLocalMax (rr a) x := by
      filter_upwards [mem_interior_iff_mem_nhds.1 hint] with y hy
      rw [hr]; exact hy.2
    have hd : HasFDerivAt (rr a) (lform (Dr a x)) x := hasPD_rr hx
    exact Dr_ne hJ hx (hmax.hasFDerivAt_eq_zero hd)

/-! ## 2. The metric is smooth, Lorentzian and flat far away -/

theorem kk_sq_le (hJ : IsRot J) {x : Ix n → ℝ} (hx : x ∈ dom a) : ∀ i, |kk a J i x| ≤ 1 := by
  have hc := cc_sq_le hx
  have hk := sum_kk_kk hJ hx
  refine forall_ix (by simp [kk]) ?_ fun i => ?_
  · exact abs_le_one_iff_mul_self_le_one.2 (by simp only [kk]; nlinarith)
  · have h1 : kk a J (Sum.inr i) x ^ 2 ≤ ∑ j, kk a J (Sum.inr j) x ^ 2 :=
      Finset.single_le_sum (f := fun j => kk a J (Sum.inr j) x ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (cc a x)])

theorem mp_lorentzian (hJ : IsRot J) {x : Ix n → ℝ} (hx : x ∈ dom a) : IsLorentzian (mp m μ a J x) := by
  have hnull : ∑ α, sgn α * kk a J α x * kk a J α x = 0 := kk_null hJ hx
  set H := HH m μ a x with hH
  let E : ℝ → Matrix (Ix n) (Ix n) ℝ := fun s =>
    Matrix.of fun α β => (if α = β then 1 else 0) + s * ((sgn α * kk a J α x) * kk a J β x)
  have hmul : ∀ s, E s * E (-s) = 1 := by
    intro s
    ext α β
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h : ∀ γ, E s α γ * E (-s) γ β = (if α = γ then (if γ = β then 1 else 0) else 0)
        + (if α = γ then -s * ((sgn γ * kk a J γ x) * kk a J β x) else 0)
        + (if γ = β then s * ((sgn α * kk a J α x) * kk a J γ x) else 0)
        - s ^ 2 * (sgn α * kk a J α x) * kk a J β x * (sgn γ * kk a J γ x * kk a J γ x) := by
      intro γ
      simp only [E, Matrix.of_apply]
      split_ifs <;> ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hnull, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  refine ⟨E (H / 2), (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (hmul (H / 2))), ?_⟩
  ext α β
  have hs : (minkowski * E (H / 2)) = Matrix.of fun γ β => sgn γ * E (H / 2) γ β := by
    ext γ β; simp [minkowski, Matrix.diagonal_mul]
  rw [Matrix.mul_assoc, hs, Matrix.mul_apply]
  have h : ∀ γ, (E (H / 2))ᵀ α γ * (Matrix.of fun γ β => sgn γ * E (H / 2) γ β) γ β
      = (if γ = α then (if γ = β then sgn γ else 0) else 0)
        + (if γ = α then H / 2 * (sgn γ * sgn γ) * (kk a J γ x * kk a J β x) else 0)
        + (if γ = β then H / 2 * (sgn γ * sgn γ) * (kk a J γ x * kk a J α x) else 0)
        + H ^ 2 / 4 * (sgn γ * sgn γ) * (kk a J α x * kk a J β x) * (sgn γ * kk a J γ x * kk a J γ x) := by
    intro γ
    simp only [E, Matrix.transpose_apply, Matrix.of_apply]
    split_ifs <;> ring
  simp only [h, sgn_sq, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, hnull, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  unfold mp
  rw [ks_apply]
  split_ifs <;> ring

theorem mp_smooth (μ' ν : Ix n) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => mp m μ a J x μ' ν) (dom a) := fun _ hx =>
  (contDiffAt_const.add ((contDiffAt_HH hx).mul ((contDiffAt_kk hx μ').mul (contDiffAt_kk hx ν)))).contDiffWithinAt

theorem far_mem {x : Ix n → ℝ} (hx : a ^ 2 < spaceSq x) : x ∈ dom a := by
  have h1 : 0 < bb a x := by unfold bb; unfold spaceSq at hx; linarith
  have h2 : 0 ≤ root a x := Real.sqrt_nonneg _
  exact Real.sqrt_pos.2 (by positivity)

theorem mp_flat_far (hJ : IsRot J) (hμ : 0 ≤ μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ x : Ix n → ℝ, R < spaceSq x → ∀ μ' ν, |mp m μ a J x μ' ν - minkowski μ' ν| ≤ δ := by
  set M := max 1 (μ / δ) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ 2 + a ^ 2, fun x hx μ' ν => ?_⟩
  have hd : x ∈ dom a := far_mem (lt_of_le_of_lt (by nlinarith [sq_nonneg M]) hx)
  have h0 : 0 < rr a x := hd
  have hr : M < rr a x := by
    rw [spaceSq_eq hd] at hx
    refine lt_of_pow_lt_pow_left₀ 2 h0.le ?_
    nlinarith [sq_nonneg (a * cc a x)]
  have hr1 : 1 ≤ rr a x := hM1.trans hr.le
  have hP : 1 ≤ PP a x := by unfold PP; nlinarith [sq_nonneg a]
  have hS : rr a x ^ 2 ≤ SS a x := by unfold SS; nlinarith [sq_nonneg (a * cc a x)]
  have hH : HH m μ a x ≤ δ := by
    have h1 : rr a x ^ 2 ≤ PP a x ^ m * SS a x := by
      calc rr a x ^ 2 = 1 * rr a x ^ 2 := (one_mul _).symm
        _ ≤ PP a x ^ m * SS a x := mul_le_mul (one_le_pow₀ hP) hS (by positivity) (by positivity)
    have h2 : μ ≤ δ * rr a x := by
      have := (le_max_right 1 (μ / δ)).trans hr.le
      rwa [div_le_iff₀ hδ, mul_comm] at this
    unfold HH psi
    rw [← mul_div_assoc, div_le_iff₀ (lt_of_lt_of_le (by positivity) h1)]
    calc rr a x * μ ≤ rr a x * (δ * rr a x) := mul_le_mul_of_nonneg_left h2 h0.le
      _ = δ * rr a x ^ 2 := by ring
      _ ≤ δ * (PP a x ^ m * SS a x) := mul_le_mul_of_nonneg_left h1 hδ.le
  have hH0 := HH_nonneg (m := m) hμ hd
  have h : mp m μ a J x μ' ν - minkowski μ' ν = HH m μ a x * (kk a J μ' x * kk a J ν x) := by
    unfold mp minkowski
    rw [ks_apply, Matrix.diagonal_apply]; ring
  rw [h, abs_mul, abs_mul, abs_of_nonneg hH0]
  have h1 := kk_sq_le hJ hd μ'
  have h2 := kk_sq_le hJ hd ν
  calc HH m μ a x * (|kk a J μ' x| * |kk a J ν x|) ≤ HH m μ a x * (1 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) hH0
    _ ≤ δ := by linarith

theorem mp_time (hμ : 0 ≤ μ) {x : Ix n → ℝ} (hx : x ∈ dom a) {v : Ix n → ℝ} (hv : v ≠ 0)
    (hc : quad (mp m μ a J x) v ≤ 0) : v (Sum.inl 0) ≠ 0 := by
  intro h0
  rw [quad_mp, h0] at hc
  have h1 : 0 ≤ HH m μ a x * kv a J x v ^ 2 := mul_nonneg (HH_nonneg hμ hx) (sq_nonneg _)
  have h2 : 0 ≤ ∑ l, v (Sum.inr l) ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  have h3 : v (Sum.inl 1) = 0 := by
    have : v (Sum.inl 1) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have h4 : ∑ l, v (Sum.inr l) ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (v (Sum.inl 1))]) h2
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg (v (Sum.inr l))).1 h4
  exact hv (funext (forall_ix h0 h3 fun l => pow_eq_zero_iff (two_ne_zero) |>.1 (h5 l (Finset.mem_univ l))))

/-- **The equal-spin Myers–Perry spacetime is a vacuum black hole**, in dimension `d = 2m + 4`, whenever its horizon function
has a largest positive zero `r₊`: smooth, Lorentzian, Ricci-flat, asymptotically flat, with black-hole region `{r ≤ r₊}`. -/
theorem mp_isVacuumBlackHole (hcard : Fintype.card n = 2 * (m + 1)) (hJ : IsRot J) (hμ : 0 ≤ μ) {rp : ℝ} (hrp : 0 < rp)
    (h0 : XX m μ a rp = 0) (hout : ∀ r, rp < r → 0 < XX m μ a r) : IsVacuumBlackHole (mp m μ a J) (dom a) where
  isOpen := isOpen_dom
  far_mem := ⟨a ^ 2, fun _ hx => far_mem hx⟩
  smooth := mp_smooth
  lorentzian _ hx := mp_lorentzian hJ hx
  time _ hx _ hv hc := mp_time hμ hx hv hc
  vacuum _ hx := mp_ricci hcard hJ μ a hx
  flat_far _ hδ := mp_flat_far hJ hμ hδ
  region_nonempty := ⟨axisPt rp, by
    rw [region_eq hJ hμ hrp h0 hout]; exact ⟨axisPt_mem hrp, (rr_axisPt hrp).le⟩⟩
  exterior_nonempty := ⟨axisPt (rp + 1), axisPt_mem (by linarith), by
    rw [region_eq hJ hμ hrp h0 hout]
    rintro ⟨-, h⟩
    rw [rr_axisPt (by linarith)] at h
    linarith⟩

/-! ## 3. The extremal mass -/

/-- The extremal radius `a/√(d − 3)`, `d = 2m + 4`. -/
noncomputable def rExt (m : ℕ) (a : ℝ) : ℝ := a / √(2 * m + 1)

/-- The extremal mass parameter `(r₀² + a²)^{m+1}/r₀`, `r₀ = rExt m a`. -/
noncomputable def muExt (m : ℕ) (a : ℝ) : ℝ := (rExt m a ^ 2 + a ^ 2) ^ (m + 1) / rExt m a

theorem rExt_pos (ha : 0 < a) : 0 < rExt m a := div_pos ha (Real.sqrt_pos.2 (by positivity))

theorem rExt_sq : (2 * m + 1) * rExt m a ^ 2 = a ^ 2 := by
  unfold rExt
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem muExt_pos (ha : 0 < a) : 0 < muExt m a := by
  have := rExt_pos (m := m) ha
  unfold muExt; positivity

/-- `XX(r) ≥ (muExt − μ) r + (r₀² + a²)^{m+1} (r − r₀)²/(2 r₀²)`. -/
theorem XX_ge (ha : 0 < a) (μ r : ℝ) :
    (muExt m a - μ) * r + (rExt m a ^ 2 + a ^ 2) ^ (m + 1) * (r - rExt m a) ^ 2 / (2 * rExt m a ^ 2) ≤ XX m μ a r := by
  have h0 := rExt_pos (m := m) ha
  have hsq := rExt_sq (m := m) (a := a)
  set r0 := rExt m a with hr0
  have hP0 : 0 < r0 ^ 2 + a ^ 2 := by positivity
  have hP0' : r0 ^ 2 + a ^ 2 = (2 * (m + 1)) * r0 ^ 2 := by rw [← hsq]; ring
  have hb : 1 + ((m + 1 : ℕ) : ℝ) * ((r ^ 2 - r0 ^ 2) / (r0 ^ 2 + a ^ 2)) ≤ (1 + (r ^ 2 - r0 ^ 2) / (r0 ^ 2 + a ^ 2)) ^ (m + 1) := by
    refine one_add_mul_le_pow ?_ (m + 1)
    rw [le_div_iff₀ hP0]
    nlinarith [sq_nonneg r, sq_nonneg a, sq_nonneg r0]
  have e1 : 1 + (r ^ 2 - r0 ^ 2) / (r0 ^ 2 + a ^ 2) = (r ^ 2 + a ^ 2) / (r0 ^ 2 + a ^ 2) := by field_simp; ring
  have e2 : ((m + 1 : ℕ) : ℝ) * ((r ^ 2 - r0 ^ 2) / (r0 ^ 2 + a ^ 2)) = (r ^ 2 - r0 ^ 2) / (2 * r0 ^ 2) := by
    rw [hP0']; push_cast; field_simp
  rw [e1, e2, div_pow, le_div_iff₀ (by positivity)] at hb
  have e3 : (muExt m a - μ) * r + (r0 ^ 2 + a ^ 2) ^ (m + 1) * (r - r0) ^ 2 / (2 * r0 ^ 2)
      = (1 + (r ^ 2 - r0 ^ 2) / (2 * r0 ^ 2)) * (r0 ^ 2 + a ^ 2) ^ (m + 1) - μ * r := by
    unfold muExt
    rw [← hr0]
    generalize (r0 ^ 2 + a ^ 2) ^ (m + 1) = Q
    field_simp; ring
  rw [e3]
  unfold XX
  linarith

theorem XX_extremal (ha : 0 < a) : XX m (muExt m a) a (rExt m a) = 0 := by
  have h0 := (rExt_pos (m := m) ha).ne'
  unfold XX muExt
  field_simp
  ring

/-- Below the extremal mass the horizon function has no zero. -/
theorem XX_pos_of_lt (ha : 0 < a) (hμ : μ < muExt m a) {r : ℝ} (hr : 0 < r) : 0 < XX m μ a r := by
  have h1 := XX_ge (m := m) ha μ r
  have h2 : 0 < (muExt m a - μ) * r := mul_pos (sub_pos.2 hμ) hr
  have h3 : 0 ≤ (rExt m a ^ 2 + a ^ 2) ^ (m + 1) * (r - rExt m a) ^ 2 / (2 * rExt m a ^ 2) := by positivity
  linarith

theorem continuous_XX : Continuous (XX m μ a) := by unfold XX; fun_prop

theorem XX_large {r : ℝ} (h1 : 1 ≤ r) (h2 : μ < r) : 0 < XX m μ a r := by
  have h3 : r ^ 2 ≤ (r ^ 2 + a ^ 2) ^ (m + 1) := by
    have h4 : 1 ≤ r ^ 2 + a ^ 2 := by nlinarith [sq_nonneg a]
    calc r ^ 2 ≤ r ^ 2 + a ^ 2 := by nlinarith [sq_nonneg a]
      _ = (r ^ 2 + a ^ 2) ^ 1 := (pow_one _).symm
      _ ≤ (r ^ 2 + a ^ 2) ^ (m + 1) := pow_le_pow_right₀ h4 (by omega)
  unfold XX
  nlinarith

/-- If the horizon function is `≤ 0` somewhere, it has a largest positive zero. -/
theorem exists_outer {r1 : ℝ} (hle : XX m μ a r1 ≤ 0) :
    ∃ rp, r1 ≤ rp ∧ XX m μ a rp = 0 ∧ ∀ r, rp < r → 0 < XX m μ a r := by
  set B := max r1 (max 1 (μ + 1)) with hB
  have hbig : ∀ r, B < r → 0 < XX m μ a r := fun r hr =>
    XX_large ((le_max_left _ _).trans ((le_max_right _ _).trans hr.le))
      (by have := (le_max_right 1 (μ + 1)).trans ((le_max_right r1 _).trans hr.le); linarith)
  have hK : IsCompact (Icc r1 B ∩ XX m μ a ⁻¹' Iic 0) := isCompact_Icc.inter_right (isClosed_Iic.preimage continuous_XX)
  obtain ⟨rp, ⟨hrp, hrp0⟩, hmax⟩ := hK.exists_isGreatest ⟨r1, ⟨le_rfl, le_max_left _ _⟩, hle⟩
  have hout : ∀ r, rp < r → 0 < XX m μ a r := by
    intro r hr
    by_contra hcon
    push Not at hcon
    have hrB : r ≤ B := by
      by_contra h
      exact absurd (hbig r (not_le.1 h)) (not_lt.2 hcon)
    exact absurd (hmax ⟨⟨hrp.1.trans hr.le, hrB⟩, hcon⟩) (not_le.2 hr)
  refine ⟨rp, hrp.1, le_antisymm hrp0 ?_, hout⟩
  refine ge_of_tendsto (continuous_XX.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi rp))) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (hout r hr).le

/-- With `XX > 0` at every radius, light escapes from every point: there is no black hole. -/
theorem region_empty (hJ : IsRot J) (hμ : 0 ≤ μ) (h : ∀ r, 0 < r → 0 < XX m μ a r) :
    blackHoleRegion (mp m μ a J) (dom a) = ∅ := by
  ext p
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨hp, R, hR⟩
  have h0 : 0 < rr a p := hp
  have hle : rr a p ≤ rr a p + |R| + 1 := by linarith [abs_nonneg R]
  obtain ⟨q, hq, hqr⟩ := escapes (m := m) hp (fun s hs => h s (h0.trans_le hs)) hJ hμ hle
  have hqd : q ∈ dom a := by
    obtain ⟨γ, w, T, hT, hγ, -, rfl⟩ := hq
    exact hγ.mem T ⟨hT, le_rfl⟩
  have h1 := hR q hq
  rw [spaceSq_eq hqd, hqr] at h1
  have h2 : 0 ≤ a ^ 2 * (1 - cc a q ^ 2) := mul_nonneg (sq_nonneg a) (sub_nonneg.2 (cc_sq_le hqd))
  nlinarith [abs_nonneg R, le_abs_self R]

/-- **There is a black hole exactly when the mass reaches the extremal mass**, for `μ, a > 0`, in every dimension
`d = 2m + 4`. -/
theorem blackHole_iff (hcard : Fintype.card n = 2 * (m + 1)) (hJ : IsRot J) (hμ : 0 < μ) (ha : 0 < a) :
    IsVacuumBlackHole (mp m μ a J) (dom a) ↔ muExt m a ≤ μ := by
  constructor
  · intro h
    by_contra hcon
    have he := region_empty (m := m) hJ hμ.le fun r hr => XX_pos_of_lt ha (not_le.1 hcon) hr
    have := h.region_nonempty
    rw [he] at this
    exact not_nonempty_empty this
  · intro h
    have h1 : XX m μ a (rExt m a) ≤ 0 := by
      have h2 := XX_extremal (m := m) ha
      have h3 := mul_le_mul_of_nonneg_right h (rExt_pos (m := m) ha).le
      unfold XX at h2 ⊢; linarith
    obtain ⟨rp, hle, h0, hout⟩ := exists_outer h1
    exact mp_isVacuumBlackHole hcard hJ hμ.le ((rExt_pos ha).trans_le hle) h0 hout

theorem extremal_out (ha : 0 < a) : ∀ r, rExt m a < r → 0 < XX m (muExt m a) a r := by
  intro r hr
  have h1 := XX_ge (m := m) ha (muExt m a) r
  have h0 := rExt_pos (m := m) ha
  have h2 : 0 < (rExt m a ^ 2 + a ^ 2) ^ (m + 1) * (r - rExt m a) ^ 2 / (2 * rExt m a ^ 2) := by
    have : 0 < r - rExt m a := sub_pos.2 hr
    positivity
  rw [sub_self, zero_mul, zero_add] at h1
  linarith

/-- **The extremal hole**: at the extremal mass the black-hole region is `{r ≤ a/√(d − 3)}`, in every dimension `d = 2m + 4`. -/
theorem extremal_region (hJ : IsRot J) (ha : 0 < a) :
    blackHoleRegion (mp m (muExt m a) a J) (dom a) = {x | x ∈ dom a ∧ rr a x ≤ rExt m a} :=
  region_eq hJ (muExt_pos ha).le (rExt_pos ha) (XX_extremal ha) (extremal_out ha)

/-- **The extremal ratio is golden exactly in `d = 8`**: `r₊/a = 1/(φ + φ⁻¹)` iff `d = 2m + 4 = 8`. -/
theorem golden_iff (ha : 0 < a) :
    rExt m a / a = 1 / (Real.goldenRatio + Real.goldenRatio⁻¹) ↔ 2 * m + 4 = 8 := by
  have h5 : Real.goldenRatio + Real.goldenRatio⁻¹ = √5 := by
    rw [Real.inv_goldenRatio, ← sub_eq_add_neg, Real.goldenRatio_sub_goldenConj]
  have h1 : rExt m a / a = 1 / √(2 * m + 1) := by unfold rExt; field_simp
  rw [h5, h1, one_div, one_div, _root_.inv_inj, Real.sqrt_inj (by positivity) (by norm_num)]
  constructor
  · intro h
    have : (2 * m + 1 : ℕ) = 5 := by exact_mod_cast h
    omega
  · intro h
    have : m = 2 := by omega
    subst this; norm_num

/-! ## 4. The standard rotation -/

/-- The quarter turn in each of `N` planes: `J e_{i0} = e_{i1}`, `J e_{i1} = −e_{i0}`. -/
def Jstd (N : ℕ) : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  Matrix.of fun p q => if p.1 = q.1 then (if p.2 = 0 ∧ q.2 = 1 then -1 else if p.2 = 1 ∧ q.2 = 0 then 1 else 0) else 0

theorem isRot_Jstd (N : ℕ) : IsRot (Jstd N) := by
  constructor
  · rintro ⟨i, u⟩ ⟨j, v⟩
    by_cases h : i = j
    · subst h; fin_cases u <;> fin_cases v <;> simp [Jstd]
    · simp [Jstd, h, Ne.symm h]
  · rintro ⟨i, u⟩ ⟨j, v⟩
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    by_cases h : i = j
    · subst h
      rw [Finset.sum_eq_single i]
      · fin_cases u <;> fin_cases v <;> simp [Jstd]
      · intro b _ hb; simp [Jstd, Ne.symm hb]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [h]
      · intro b _
        by_cases hb : i = b
        · subst hb; simp [Jstd, h]
        · simp [Jstd, hb]

theorem card_planes (m : ℕ) : Fintype.card (Fin (m + 1) × Fin 2) = 2 * (m + 1) := by simp; ring

end RH.MPHole
