import Vendor.Whole.Dec24.GravityLaw.Gowdy.Cone

/-!
# The null velocities have a limit at every point of the circle

* `riccati_limit`: a bounded solution of `y' = v² − y² + o(1)` tends to `v` or to `−v`.
* `coneF θ₀`: the filter `τ → ∞` with `|θ − θ₀| ≤ e^(−τ)`.
* `cone_velocity`: for every `θ₀` there is a `σ` with `a → (σ, 0)`, `b → (σ, 0)` along `coneF θ₀`.
* `cone_transverse`: the transverse derivatives `Dp a`, `Dm b` tend to `0` along `coneF θ₀`.

On the proof path: `σ` is the asymptotic velocity of the point `θ₀` of space.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Gowdy

open RH.GravityLaw RH.GravityLaw.Calculus
open scoped BigOperators Topology
open Filter Set

/-! ## 1. The Riccati equation with a vanishing error -/

theorem riccati_limit {y y' : ℝ → ℝ} {T v : ℝ} (hv : 0 ≤ v) (hd : ∀ s, T < s → HasDerivAt y (y' s) s)
    (h1 : ∀ ε, 0 < ε → ∃ τ, ∀ s, τ ≤ s → |y' s - (v ^ 2 - y s ^ 2)| ≤ ε)
    (h2 : ∀ ε, 0 < ε → ∃ τ, ∀ s, τ ≤ s → y s ^ 2 ≤ v ^ 2 + ε) :
    ∃ σ, σ ^ 2 = v ^ 2 ∧ Tendsto y atTop (𝓝 σ) := by
  rcases hv.eq_or_lt with rfl | hv0
  · refine ⟨0, rfl, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
    obtain ⟨τ, hτ⟩ := h2 ((ε / 2) ^ 2) (by positivity)
    refine ⟨τ, fun s hs => ?_⟩
    have h := hτ s hs
    have h3 : |y s| ≤ ε / 2 := abs_le_of_sq_le_sq (by linarith) (by linarith)
    rw [Real.dist_eq, sub_zero]; linarith
  by_cases hm : Tendsto y atTop (𝓝 (-v))
  · exact ⟨-v, by ring, hm⟩
  refine ⟨v, rfl, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  rw [Metric.tendsto_atTop] at hm
  push Not at hm
  obtain ⟨ε0, hε0, hfar⟩ := hm
  set e : ℝ := min (ε / 2) (min (ε0 / 2) (v / 2)) with he
  have e0 : 0 < e := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have e1 : e ≤ ε / 2 := min_le_left _ _
  have e2 : e ≤ ε0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : e ≤ v / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have ee : 0 < e ^ 2 := by positivity
  obtain ⟨τ1, hτ1⟩ := h1 (e ^ 2 / 2) (by positivity)
  obtain ⟨τ2, hτ2⟩ := h2 (e ^ 2) ee
  have hbox : ∀ s, τ2 ≤ s → |y s| ≤ v + e := fun s hs =>
    abs_le_of_sq_le_sq (by have := hτ2 s hs; nlinarith) (by linarith)
  have hup : ∀ s, τ1 ≤ s → -v + e ≤ y s → y s ≤ v - e → e ^ 2 / 2 ≤ y' s := fun s hs l r => by
    have := (abs_le.1 (hτ1 s hs)).1
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ v - y s - e) (by linarith : (0 : ℝ) ≤ v + y s - e)]
  obtain ⟨s1, hs1, hy1⟩ := hfar (max (max τ1 τ2) (T + 1))
  have s1a : τ1 ≤ s1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hs1
  have s1b : τ2 ≤ s1 := ((le_max_right _ _).trans (le_max_left _ _)).trans hs1
  have s1c : T < s1 := by have := (le_max_right (max τ1 τ2) (T + 1)).trans hs1; linarith
  have hstart : -v + e ≤ y s1 := by
    rw [Real.dist_eq] at hy1
    have hb := (abs_le.1 (hbox s1 s1b)).1
    by_contra hc
    push Not at hc
    have : |y s1 - -v| < ε0 := by rw [abs_lt]; constructor <;> linarith
    linarith
  -- first barrier: a rising line
  set s2 : ℝ := s1 + (2 * v - 2 * e) / (e ^ 2 / 4) with hs2
  have h12 : s1 ≤ s2 := by
    have : 0 ≤ (2 * v - 2 * e) / (e ^ 2 / 4) := div_nonneg (by linarith) (by positivity)
    linarith
  have hslope : e ^ 2 / 4 * (s2 - s1) = 2 * v - 2 * e := by rw [hs2]; field_simp; ring
  have b1 := image_le_of_deriv_right_lt_deriv_boundary (f := fun s => -y s) (f' := fun s => -y' s) (a := s1) (b := s2)
    (B := fun s => -(-v + e + e ^ 2 / 4 * (s - s1))) (B' := fun _ => -(e ^ 2 / 4))
    (fun s hs => (hd s (s1c.trans_le hs.1)).continuousAt.neg.continuousWithinAt)
    (fun s hs => (hd s (s1c.trans_le hs.1)).neg.hasDerivWithinAt) (by simp only [sub_self, mul_zero, add_zero]; linarith)
    (fun s => by
      have := (((((hasDerivAt_id' s).sub_const s1).const_mul (e ^ 2 / 4)).const_add (-v + e))).fun_neg
      exact this.congr_deriv (by ring))
    (fun s hs heq => by
      have h3 : 0 ≤ e ^ 2 / 4 * (s - s1) := mul_nonneg (by positivity) (by linarith [hs.1])
      have h4 : e ^ 2 / 4 * (s - s1) ≤ e ^ 2 / 4 * (s2 - s1) := mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity)
      have := hup s (s1a.trans hs.1) (by linarith) (by linarith)
      linarith) (right_mem_Icc.2 h12)
  have hs2y : v - e ≤ y s2 := by linarith
  refine ⟨s2, fun s hs => ?_⟩
  have b2 := image_le_of_deriv_right_lt_deriv_boundary (f := fun s => -y s) (f' := fun s => -y' s) (a := s2) (b := s)
    (B := fun _ => -(v - e)) (B' := fun _ => 0)
    (fun u hu => (hd u (s1c.trans_le (h12.trans hu.1))).continuousAt.neg.continuousWithinAt)
    (fun u hu => (hd u (s1c.trans_le (h12.trans hu.1))).neg.hasDerivWithinAt) (by linarith)
    (fun u => hasDerivAt_const _ _)
    (fun u hu heq => by
      have := hup u (s1a.trans (h12.trans hu.1)) (by linarith) (by linarith)
      linarith) (right_mem_Icc.2 hs)
  have hb := (abs_le.1 (hbox s (s1b.trans (h12.trans hs)))).2
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-! ## 2. The shrinking interval as a filter -/

/-- `τ → ∞` with `|θ − θ₀| ≤ e^(−τ)`. -/
def coneF (θ : ℝ) : Filter (Coord 2) :=
  comap (fun r : Coord 2 => r 0) atTop ⊓ 𝓟 {r | |r 1 - θ| ≤ Real.exp (-r 0)}

theorem eventually_coneF {θ : ℝ} {p : Coord 2 → Prop} :
    (∀ᶠ r in coneF θ, p r) ↔ ∃ τ, ∀ t, τ ≤ t → ∀ x, |x - θ| ≤ Real.exp (-t) → p (pt t x) := by
  rw [coneF, eventually_inf_principal, eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨τ, h⟩; exact ⟨τ, fun t ht x hx => h t ht (pt t x) rfl hx⟩
  · rintro ⟨τ, h⟩
    refine ⟨τ, fun t ht r hr hx => ?_⟩
    subst hr
    have := h (r 0) ht (r 1) hx
    rwa [pt_eta] at this

theorem tendsto_coneF {θ c : ℝ} {F : Coord 2 → ℝ} :
    Tendsto F (coneF θ) (𝓝 c) ↔
      ∀ ε, 0 < ε → ∃ τ, ∀ t, τ ≤ t → ∀ x, |x - θ| ≤ Real.exp (-t) → |F (pt t x) - c| ≤ ε := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    obtain ⟨τ, hτ⟩ := eventually_coneF.1 (h ε hε)
    exact ⟨τ, fun t ht x hx => (hτ t ht x hx).le⟩
  · intro h ε hε
    obtain ⟨τ, hτ⟩ := h (ε / 2) (by linarith)
    exact eventually_coneF.2 ⟨τ, fun t ht x hx => by rw [Real.dist_eq]; have := hτ t ht x hx; linarith⟩

/-- The point `θ₀` itself stays in the interval. -/
theorem tendsto_center (θ : ℝ) : Tendsto (fun t => pt t θ) atTop (coneF θ) := by
  intro s hs
  obtain ⟨τ, h⟩ := (eventually_coneF (p := fun r => r ∈ s)).1 hs
  exact mem_atTop_sets.2 ⟨τ, fun t ht => h t ht θ (by simpa using (Real.exp_pos _).le)⟩

/-- The edge `θ = θ₀ + e^(−τ)` stays in the interval. -/
theorem tendsto_edge (θ : ℝ) : Tendsto (fun t => pt t (θ + Real.exp (-t))) atTop (coneF θ) := by
  intro s hs
  obtain ⟨τ, h⟩ := (eventually_coneF (p := fun r => r ∈ s)).1 hs
  exact mem_atTop_sets.2 ⟨τ, fun t ht => h t ht _ (by rw [add_sub_cancel_left, abs_of_pos (Real.exp_pos _)])⟩

theorem tendsto_coneF_refl {θ c : ℝ} {F : Coord 2 → ℝ} (h : Tendsto F (coneF θ) (𝓝 c)) :
    Tendsto (fun r => F (refl r)) (coneF (-θ)) (𝓝 c) := by
  rw [tendsto_coneF] at h ⊢
  intro ε hε
  obtain ⟨τ, hτ⟩ := h ε hε
  exact ⟨τ, fun t ht x hx => hτ t ht (-x) (by rwa [show -x - θ = -(x - -θ) by ring, abs_neg])⟩

/-! ## 3. The limit of the null velocities -/

variable {T0 ℓ : ℝ} {a1 a2 b1 b2 : Coord 2 → ℝ}

theorem abs_le_of_sq_add {x y ε : ℝ} (hε : 0 < ε) (h : x * x + y * y ≤ ε ^ 2) : |x| ≤ ε ∧ |y| ≤ ε :=
  ⟨abs_le_of_sq_le_sq (by nlinarith [mul_self_nonneg y]) hε.le,
    abs_le_of_sq_le_sq (by nlinarith [mul_self_nonneg x]) hε.le⟩

/-- `cone_limit` as limits along `coneF`. -/
theorem cone_limit_tendsto (h : NullSys T0 ℓ a1 a2 b1 b2) (θ : ℝ) :
    ∃ L, 0 ≤ L ∧ Tendsto (nsq a1 a2) (coneF θ) (𝓝 L) ∧ Tendsto (nsq b1 b2) (coneF θ) (𝓝 L) ∧
      Tendsto (fun r => a1 r - b1 r) (coneF θ) (𝓝 0) ∧ Tendsto (fun r => a2 r - b2 r) (coneF θ) (𝓝 0) := by
  obtain ⟨L, hL, H⟩ := cone_limit h θ
  refine ⟨L, hL, ?_, ?_, ?_, ?_⟩ <;> rw [tendsto_coneF] <;> intro ε hε
  · obtain ⟨τ, -, hτ⟩ := H ε hε
    exact ⟨τ, fun t ht x hx => (hτ t ht x hx).1⟩
  · obtain ⟨τ, -, hτ⟩ := H ε hε
    exact ⟨τ, fun t ht x hx => (hτ t ht x hx).2.1⟩
  · obtain ⟨τ, -, hτ⟩ := H (ε ^ 2) (by positivity)
    exact ⟨τ, fun t ht x hx => by rw [sub_zero]; exact (abs_le_of_sq_add hε (hτ t ht x hx).2.2).1⟩
  · obtain ⟨τ, -, hτ⟩ := H (ε ^ 2) (by positivity)
    exact ⟨τ, fun t ht x hx => by rw [sub_zero]; exact (abs_le_of_sq_add hε (hτ t ht x hx).2.2).2⟩

/-- On the edge `θ = θ₀ + e^(−τ)` the velocity tends to `(σ, 0)`. -/
theorem edge_velocity (h : NullSys T0 ℓ a1 a2 b1 b2) (θ : ℝ) :
    ∃ σ, Tendsto (fun t => a1 (pt t (θ + Real.exp (-t)))) atTop (𝓝 σ) ∧
      Tendsto (fun t => a2 (pt t (θ + Real.exp (-t))) ^ 2) atTop (𝓝 0) := by
  obtain ⟨L, hL, hA, hB, h1, h2⟩ := cone_limit_tendsto h θ
  obtain ⟨T1, hT⟩ : ∃ T1, T0 < T1 := ⟨T0 + 1, by linarith⟩
  obtain ⟨C, g⟩ := h.exists_good hT
  have eA := hA.comp (tendsto_edge θ)
  have e1 := h1.comp (tendsto_edge θ)
  have e2 := h2.comp (tendsto_edge θ)
  set y : ℝ → ℝ := fun t => a1 (pt t (θ + Real.exp (-t))) with hy
  have hv : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL
  have herr : Tendsto (fun s => Dm a1 (pt s (θ + Real.exp (-s))) - (Real.sqrt L ^ 2 - y s ^ 2)) atTop (𝓝 0) := by
    have hbd : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun s => a2 (pt s (θ + Real.exp (-s)))) :=
      ⟨C, eventually_map.2 ((eventually_ge_atTop T1).mono fun s hs => (g.a2 s hs _).1)⟩
    have k1 := isBoundedUnder_le_mul_tendsto_zero hbd e2
    have k := ((k1.neg.add (e1.div_const (-2))).add (eA.sub_const L))
    simp only [neg_zero, zero_div, sub_self, add_zero] at k
    refine k.congr' ?_
    filter_upwards [eventually_gt_atTop T0] with s hs
    rw [h.ea1 _ hs, hv]
    simp only [Function.comp, nsq, hy]; ring
  obtain ⟨σ, hσ, hlim⟩ := riccati_limit (y := y) (y' := fun s => Dm a1 (pt s (θ + Real.exp (-s)))) (T := T0)
    (Real.sqrt_nonneg L) (fun s hs => hasDerivAt_Dm (h.da1 hs))
    (fun ε hε => by
      obtain ⟨τ, hτ⟩ := Metric.tendsto_atTop.1 herr ε hε
      exact ⟨τ, fun s hs => by have := hτ s hs; rw [Real.dist_eq, sub_zero] at this; exact this.le⟩)
    (fun ε hε => by
      obtain ⟨τ, hτ⟩ := Metric.tendsto_atTop.1 eA ε hε
      refine ⟨τ, fun s hs => ?_⟩
      have := hτ s hs
      rw [Real.dist_eq] at this
      have h3 := (abs_lt.1 this).2
      simp only [Function.comp, nsq] at h3
      rw [hv]; simp only [hy]
      nlinarith [mul_self_nonneg (a2 (pt s (θ + Real.exp (-s))))])
  refine ⟨σ, hlim, ?_⟩
  have k := eA.sub (hlim.pow 2)
  rw [hσ, hv, sub_self] at k
  refine k.congr fun s => ?_
  simp only [Function.comp, nsq, hy]; ring

/-- The null curve `θ = x + e^(−t) − e^(−s)` that leaves `(t, x)` to the right. -/
def cp (t x s : ℝ) : Coord 2 := pt s (x + Real.exp (-t) - Real.exp (-s))

@[simp] theorem cp_zero (t x s : ℝ) : cp t x s 0 = s := rfl
@[simp] theorem cp_self (t x : ℝ) : cp t x t = pt t x := by simp [cp]
theorem hasDerivAt_cp {F : Coord 2 → ℝ} {t x s : ℝ} (hF : DifferentiableAt ℝ F (cp t x s)) :
    HasDerivAt (fun s => F (cp t x s)) (Dp F (cp t x s)) s := hasDerivAt_Dp hF

theorem curve_alg {B1 B2 A2 C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 ≤ δ) (m1 : |B1| ≤ C) (m2 : |B2| ≤ C) (m3 : |A2 - B2| ≤ δ) :
    2 * C * (-(2 * C * δ) - B2 * B2) ≤ 2 * (B2 * (-(B1 * A2) + (A2 - B2) / 2)) := by
  have hC0 : 0 ≤ C := by linarith
  have n1 : |B2 * (A2 - B2)| ≤ C * δ := by
    rw [abs_mul]; exact mul_le_mul m2 m3 (abs_nonneg _) hC0
  have n2 : |B1 * (B2 * (A2 - B2))| ≤ C * (C * δ) := by
    rw [abs_mul]; exact mul_le_mul m1 n1 (abs_nonneg _) hC0
  have n3 : B1 * (B2 * B2) ≤ C * (B2 * B2) := mul_le_mul_of_nonneg_right (abs_le.1 m1).2 (mul_self_nonneg _)
  have n4 : C * δ ≤ C * (C * δ) := le_mul_of_one_le_left (by positivity) hC
  have e : 2 * (B2 * (-(B1 * A2) + (A2 - B2) / 2)) =
      -2 * (B1 * (B2 * B2)) - 2 * (B1 * (B2 * (A2 - B2))) + B2 * (A2 - B2) := by ring
  have e' : 2 * C * (-(2 * C * δ) - B2 * B2) = -4 * (C * (C * δ)) - 2 * (C * (B2 * B2)) := by ring
  rw [e, e']
  have n5 := (abs_le.1 n1).1
  have n6 := (abs_le.1 n2).2
  have n7 : 0 ≤ C * (C * δ) := by positivity
  linarith

set_option maxHeartbeats 1000000 in
/-- **The velocity on the whole shrinking interval.** For every `θ₀` there is a `σ` such that, uniformly on
`|θ − θ₀| ≤ e^(−τ)` as `τ → ∞`, `a → (σ, 0)` and `b → (σ, 0)`. -/
theorem cone_velocity (h : NullSys T0 ℓ a1 a2 b1 b2) (θ : ℝ) :
    ∃ σ, Tendsto a1 (coneF θ) (𝓝 σ) ∧ Tendsto a2 (coneF θ) (𝓝 0) ∧
      Tendsto b1 (coneF θ) (𝓝 σ) ∧ Tendsto b2 (coneF θ) (𝓝 0) := by
  obtain ⟨L, hL, hA, hB, h1, h2⟩ := cone_limit_tendsto h θ
  obtain ⟨T1, hT⟩ : ∃ T1, T0 < T1 := ⟨T0 + 1, by linarith⟩
  obtain ⟨C, g⟩ := h.exists_good hT
  have hC := g.one
  obtain ⟨σ, s1, s2⟩ := edge_velocity h θ
  have key : ∀ ε, 0 < ε → ∃ τ, ∀ t, τ ≤ t → ∀ x, |x - θ| ≤ Real.exp (-t) →
      |b1 (pt t x) - σ| ≤ ε ∧ |b2 (pt t x)| ≤ ε := by
    intro ε hε
    set κ : ℝ := min 1 (ε / (4 * C)) with hκ
    have κ0 : 0 < κ := lt_min one_pos (by positivity)
    have κ1 : κ ≤ 1 := min_le_left _ _
    have hCκ : C * κ ≤ ε / 4 := by
      calc C * κ ≤ C * (ε / (4 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
        _ = ε / 4 := by field_simp
    set W : ℝ := Real.log (2 / κ) with hW
    have W0 : 0 ≤ W := Real.log_nonneg (by rw [le_div_iff₀ κ0]; linarith)
    have hexpW : Real.exp (-W) = κ / 2 := by rw [hW, Real.exp_neg, Real.exp_log (by positivity)]; field_simp
    set μ : ℝ := ε / (4 * (C * W + 1)) with hμ
    have hCW : 0 ≤ C * W := by positivity
    have μ0 : 0 < μ := by positivity
    have hμ1 : μ * (C * W + 1) = ε / 4 := by rw [hμ]; field_simp
    set E : ℝ := Real.exp (2 * C * W) with hE
    have E0 : 0 < E := Real.exp_pos _
    set δ : ℝ := min 1 (min (ε / (4 * (W + 2))) (μ ^ 2 / (E * (4 + 2 * C)))) with hδ
    have δ0 : 0 < δ := lt_min one_pos (lt_min (by positivity) (by positivity))
    have δ1 : δ ≤ 1 := min_le_left _ _
    have δ2 : δ * (W + 2) ≤ ε / 4 := by
      calc δ * (W + 2) ≤ ε / (4 * (W + 2)) * (W + 2) :=
            mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
        _ = ε / 4 := by field_simp
    have δ3 : (4 + 2 * C) * δ * E ≤ μ ^ 2 := by
      calc (4 + 2 * C) * δ * E ≤ (4 + 2 * C) * (μ ^ 2 / (E * (4 + 2 * C))) * E := by
            gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ = μ ^ 2 := by field_simp
    obtain ⟨τ1, k1⟩ := tendsto_coneF.1 h1 δ δ0
    obtain ⟨τ2, k2⟩ := tendsto_coneF.1 h2 δ δ0
    obtain ⟨τ3, k3⟩ := Metric.tendsto_atTop.1 s1 δ δ0
    obtain ⟨τ4, k4⟩ := Metric.tendsto_atTop.1 s2 δ δ0
    refine ⟨max T1 (max (max τ1 τ2) (max τ3 τ4)), fun t ht x hx => ?_⟩
    have t1 : T1 ≤ t := (le_max_left _ _).trans ht
    have ht' := (le_max_right _ _).trans ht
    have t2 : τ1 ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht'
    have t3 : τ2 ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht'
    have t4 : τ3 ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht'
    have t5 : τ4 ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht'
    have p0 := Real.exp_pos (-t)
    have hx' := abs_le.1 hx
    -- move away from the left edge
    obtain ⟨x', hx1, hx2, hx3⟩ : ∃ x', κ * Real.exp (-t) ≤ x' - θ + Real.exp (-t) ∧ x' - θ ≤ Real.exp (-t) ∧
        |x - x'| ≤ κ * Real.exp (-t) := by
      have hκt : κ * Real.exp (-t) ≤ Real.exp (-t) := mul_le_of_le_one_left p0.le κ1
      rcases le_total (κ * Real.exp (-t)) (x - θ + Real.exp (-t)) with hc | hc
      · exact ⟨x, hc, hx'.2, by simpa using mul_nonneg κ0.le p0.le⟩
      · exact ⟨θ - Real.exp (-t) + κ * Real.exp (-t), by linarith, by linarith,
          by rw [abs_le]; constructor <;> linarith⟩
    have hmove : ∀ F : Coord 2 → ℝ, BddBy T1 C F → (∀ r : Coord 2, T0 < r 0 → DifferentiableAt ℝ F r) →
        |F (pt t x) - F (pt t x')| ≤ ε / 4 := fun F hF hd => by
      refine (hF.theta hT hd t1 x' x).trans ?_
      calc C * Real.exp t * |x - x'| ≤ C * Real.exp t * (κ * Real.exp (-t)) :=
            mul_le_mul_of_nonneg_left hx3 (by positivity)
        _ = C * κ * (Real.exp t * Real.exp (-t)) := by ring
        _ = C * κ := by rw [← Real.exp_add]; simp
        _ ≤ ε / 4 := hCκ
    -- the time at which the null curve from `(t, x')` meets the edge
    set z : ℝ := (x' - θ + Real.exp (-t)) / 2 with hz
    have z1 : κ / 2 * Real.exp (-t) ≤ z := by rw [hz]; linarith
    have z2 : z ≤ Real.exp (-t) := by rw [hz]; linarith
    have z0 : 0 < z := (by positivity : 0 < κ / 2 * Real.exp (-t)).trans_le z1
    set u : ℝ := -Real.log z with hu
    have ez : Real.exp (-u) = z := by rw [hu, neg_neg, Real.exp_log z0]
    have u1 : t ≤ u := by have := Real.exp_le_exp.1 (ez.le.trans z2); linarith
    have u2 : u ≤ t + W := by
      have : Real.exp (-(t + W)) ≤ Real.exp (-u) := by
        rw [ez, neg_add, Real.exp_add, hexpW]; linarith
      have := Real.exp_le_exp.1 this; linarith
    have hin : ∀ s ∈ Icc t u, |x' + Real.exp (-t) - Real.exp (-s) - θ| ≤ Real.exp (-s) := fun s hs => by
      have : z ≤ Real.exp (-s) := by rw [← ez]; exact Real.exp_le_exp.2 (by linarith [hs.2])
      rw [abs_le]; constructor <;> linarith
    have hend : cp t x' u = pt u (θ + Real.exp (-u)) := by simp only [cp, ez]; congr 1; rw [hz]; ring
    have hr : ∀ s ∈ Icc t u, T0 < cp t x' s 0 := fun s hs => hT.trans_le (t1.trans hs.1)
    have c1 : ∀ s ∈ Icc t u, |a1 (cp t x' s) - b1 (cp t x' s)| ≤ δ := fun s hs => by
      have := k1 s (t2.trans hs.1) _ (hin s hs); rwa [sub_zero] at this
    have c2 : ∀ s ∈ Icc t u, |a2 (cp t x' s) - b2 (cp t x' s)| ≤ δ := fun s hs => by
      have := k2 s (t3.trans hs.1) _ (hin s hs); rwa [sub_zero] at this
    have c3 := k3 u (t4.trans u1)
    have c4 := k4 u (t5.trans u1)
    rw [Real.dist_eq] at c3 c4
    rw [sub_zero] at c4
    rw [← hend] at c3 c4
    -- `b₂` is small on the whole curve
    have q : ∀ s ∈ Icc t u, |b2 (cp t x' s)| ≤ μ := fun s hs => by
      have hd := damp_ge (f := fun s => nsq b2 (fun _ => 0) (cp t x' s)) (f' := fun s => 2 * (b2 (cp t x' s) * Dp b2 (cp t x' s)))
        (κ := 2 * C) (N := -(2 * C * δ)) hs.2
        (fun v hv => by
          have hv' : v ∈ Icc t u := ⟨hs.1.trans hv.1, hv.2⟩
          have hdiff := h.db2 (hr v hv')
          have := hasDerivAt_cp (differentiableAt_nsq hdiff (differentiableAt_const (0 : ℝ)))
          rw [Dp_nsq hdiff (differentiableAt_const _)] at this
          simpa using this)
        (fun v hv => by
          have hv' : v ∈ Icc t u := ⟨hs.1.trans hv.1, hv.2⟩
          rw [h.eb2 _ (hr v hv')]
          have m1 := (g.b1 v (t1.trans hv'.1) (x' + Real.exp (-t) - Real.exp (-v))).1
          have m2 := (g.b2 v (t1.trans hv'.1) (x' + Real.exp (-t) - Real.exp (-v))).1
          have m3 := c2 v hv'
          change |b1 (cp t x' v)| ≤ C at m1
          change |b2 (cp t x' v)| ≤ C at m2
          simp only [nsq, mul_zero, add_zero]
          exact curve_alg hC δ0.le m1 m2 m3)
      simp only [nsq, mul_zero, add_zero] at hd
      have w1 : Real.exp (-(2 * C * W)) ≤ Real.exp (-(2 * C * (u - s))) :=
        Real.exp_le_exp.2 (by nlinarith [hs.1])
      have w2 : 0 ≤ b2 (cp t x' s) * b2 (cp t x' s) + 2 * C * δ :=
        add_nonneg (mul_self_nonneg _) (by positivity)
      have w3 : (b2 (cp t x' s) * b2 (cp t x' s) + 2 * C * δ) * Real.exp (-(2 * C * W)) ≤
          b2 (cp t x' u) * b2 (cp t x' u) + 2 * C * δ := by
        have := mul_le_mul_of_nonneg_left w1 w2; linarith
      have w4 : b2 (cp t x' u) * b2 (cp t x' u) ≤ 4 * δ := by
        have n1 := c2 u (right_mem_Icc.2 u1)
        have n2 := (abs_lt.1 c4).2
        have n3 : (a2 (cp t x' u) - b2 (cp t x' u)) ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith [(abs_le.1 n1).1]) (abs_le.1 n1).2
        nlinarith [sq_nonneg (2 * a2 (cp t x' u) - b2 (cp t x' u))]
      have w5 : b2 (cp t x' s) * b2 (cp t x' s) + 2 * C * δ ≤ (4 + 2 * C) * δ * E := by
        have n1 : Real.exp (-(2 * C * W)) * E = 1 := by rw [hE, ← Real.exp_add]; simp
        have n2 := mul_le_mul_of_nonneg_right (w3.trans (by linarith : _ ≤ (4 + 2 * C) * δ)) E0.le
        rwa [mul_assoc, n1, mul_one] at n2
      refine abs_le_of_sq_le_sq ?_ μ0.le
      have : 0 ≤ 2 * C * δ := by positivity
      nlinarith
    -- so `b₁` hardly moves
    have hb1 : |b1 (cp t x' u) - b1 (cp t x' t)| ≤ (C * μ + δ) * W := by
      have := (convex_Icc t u).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => b1 (cp t x' s)) (C := C * μ + δ)
        (fun s hs => (hasDerivAt_cp (h.db1 (hr s hs))).hasDerivWithinAt) (fun s hs => by
          rw [h.eb1 _ (hr s hs), Real.norm_eq_abs]
          have m1 := q s hs
          have m2 := (g.a2 s (t1.trans hs.1) (x' + Real.exp (-t) - Real.exp (-s))).1
          change |a2 (cp t x' s)| ≤ C at m2
          have n1 : |b2 (cp t x' s) * a2 (cp t x' s)| ≤ μ * C := by
            rw [abs_mul]; exact mul_le_mul m1 m2 (abs_nonneg _) μ0.le
          have n2 := abs_le.1 (c1 s hs)
          have n3 := abs_le.1 n1
          rw [abs_le]; constructor <;> linarith [n2.1, n2.2, n3.1, n3.2])
        (left_mem_Icc.2 u1) (right_mem_Icc.2 u1)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ u - t)] at this
      exact this.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have r1 := abs_le.1 (hmove b1 g.b1 fun _ hr => h.db1 hr)
    have r2 := abs_le.1 (hmove b2 g.b2 fun _ hr => h.db2 hr)
    have r3 := q t (left_mem_Icc.2 u1)
    rw [cp_self] at hb1 r3
    have r4 := abs_le.1 hb1
    have r5 := abs_le.1 r3
    have r6 := abs_le.1 (c1 u (right_mem_Icc.2 u1))
    have r7 := abs_lt.1 c3
    have v1 : 0 ≤ μ * (C * W) := mul_nonneg μ0.le hCW
    have v2 : μ * (C * W) + μ = ε / 4 := by rw [← hμ1]; ring
    have v3 : (C * μ + δ) * W = μ * (C * W) + δ * W := by ring
    have v4 : δ * W + 2 * δ ≤ ε / 4 := by linarith [δ2]
    rw [v3] at r4
    constructor <;> rw [abs_le] <;> constructor <;>
      linarith [r1.1, r1.2, r2.1, r2.2, r4.1, r4.2, r5.1, r5.2, r6.1, r6.2, r7.1, r7.2]
  have B1 : Tendsto b1 (coneF θ) (𝓝 σ) := tendsto_coneF.2 fun ε hε => by
    obtain ⟨τ, hτ⟩ := key ε hε
    exact ⟨τ, fun t ht x hx => (hτ t ht x hx).1⟩
  have B2 : Tendsto b2 (coneF θ) (𝓝 0) := tendsto_coneF.2 fun ε hε => by
    obtain ⟨τ, hτ⟩ := key ε hε
    exact ⟨τ, fun t ht x hx => by rw [sub_zero]; exact (hτ t ht x hx).2⟩
  refine ⟨σ, ?_, ?_, B1, B2⟩
  · simpa using h1.add B1
  · simpa using h2.add B2

/-! ## 4. The transverse derivatives -/

theorem transverse_a (h : NullSys T0 ℓ a1 a2 b1 b2) {θ σ : ℝ} (A1 : Tendsto a1 (coneF θ) (𝓝 σ))
    (A2 : Tendsto a2 (coneF θ) (𝓝 0)) (B1 : Tendsto b1 (coneF θ) (𝓝 σ)) (B2 : Tendsto b2 (coneF θ) (𝓝 0)) :
    Tendsto (Dp a1) (coneF θ) (𝓝 0) ∧ Tendsto (Dp a2) (coneF θ) (𝓝 0) := by
  obtain ⟨T1, hT⟩ : ∃ T1, T0 < T1 := ⟨T0 + 1, by linarith⟩
  obtain ⟨K, hK, hAB⟩ := h.density_bound hT
  obtain ⟨H, hH, hc⟩ := h.c_bound hT
  have hf : Tendsto (fun r => forcing K (a1 r) (a2 r) (b1 r) (b2 r)) (coneF θ) (𝓝 0) := by
    have := (((((A2.pow 2).add (B2.pow 2)).const_mul (2 * K)).add
      (((A1.sub B1).pow 2).add ((A2.sub B2).pow 2)))).const_mul (6 * (K + 1))
    simpa [forcing] using this
  have key : ∀ ε, 0 < ε → ∃ τ, ∀ t, τ ≤ t → ∀ x, |x - θ| ≤ Real.exp (-t) →
      nsq (Dp a1) (Dp a2) (pt t x) ≤ ε ^ 2 := fun ε hε => by
    obtain ⟨R, hR0, hR⟩ := exists_exp_small H (half_pos (pow_pos hε 2))
    obtain ⟨τ, hτ⟩ := tendsto_coneF.1 hf (ε ^ 2) (pow_pos hε 2)
    refine ⟨max τ T1 + R, fun t ht x hx => ?_⟩
    have m1 := le_max_left τ T1
    have m2 := le_max_right τ T1
    have hstep := h.c_step (T1 := t - R) (t := t) (x := x) (G := ε ^ 2 / 2) (by linarith) (by linarith) hK
      (fun s hs => hAB s (by linarith [hs.1]) _) (fun s hs => by
        have := hτ s (by linarith [hs.1]) (x - Real.exp (-t) + Real.exp (-s))
          (backClosed_cone (t - R) θ s t x hs.1 hs.2 hx).1
        rw [sub_zero] at this
        have := (abs_le.1 this).2
        unfold cm; linarith)
    have n1 : nsq (Dp a1) (Dp a2) (cm t x (t - R)) ≤ H := hc (t - R) (by linarith) _
    have n2 := Real.exp_pos (-(2 * (t - (t - R))))
    have n3 : Real.exp (-(2 * (t - (t - R)))) ≤ Real.exp (-R) := Real.exp_le_exp.2 (by linarith)
    have n4 : 0 < ε ^ 2 := pow_pos hε 2
    nlinarith [mul_le_mul_of_nonneg_right n1 n2.le, mul_le_mul_of_nonneg_left n3 hH]
  constructor <;> rw [tendsto_coneF] <;> intro ε hε <;> obtain ⟨τ, hτ⟩ := key ε hε
  · exact ⟨τ, fun t ht x hx => by rw [sub_zero]; exact (abs_le_of_sq_add hε (hτ t ht x hx)).1⟩
  · exact ⟨τ, fun t ht x hx => by rw [sub_zero]; exact (abs_le_of_sq_add hε (hτ t ht x hx)).2⟩

theorem eventually_gt_coneF (θ T : ℝ) : ∀ᶠ r in coneF θ, T < r 0 :=
  eventually_coneF.2 ⟨T + 1, fun t ht x _ => by show T < t; linarith⟩

/-- **The transverse derivatives vanish in the limit.** -/
theorem cone_transverse (h : NullSys T0 ℓ a1 a2 b1 b2) {θ σ : ℝ} (A1 : Tendsto a1 (coneF θ) (𝓝 σ))
    (A2 : Tendsto a2 (coneF θ) (𝓝 0)) (B1 : Tendsto b1 (coneF θ) (𝓝 σ)) (B2 : Tendsto b2 (coneF θ) (𝓝 0)) :
    Tendsto (Dp a1) (coneF θ) (𝓝 0) ∧ Tendsto (Dp a2) (coneF θ) (𝓝 0) ∧
      Tendsto (Dm b1) (coneF θ) (𝓝 0) ∧ Tendsto (Dm b2) (coneF θ) (𝓝 0) := by
  have ha := transverse_a h A1 A2 B1 B2
  have hb := transverse_a h.swap (tendsto_coneF_refl B1) (tendsto_coneF_refl B2) (tendsto_coneF_refl A1)
    (tendsto_coneF_refl A2)
  refine ⟨ha.1, ha.2, ?_, ?_⟩
  · have := tendsto_coneF_refl hb.1
    rw [neg_neg] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_coneF θ T0] with r hr
    have e : refl (refl r) = r := by ext i; fin_cases i <;> simp [refl, pt]
    rw [Dp_refl (by rw [e]; exact h.db1 hr), e]
  · have := tendsto_coneF_refl hb.2
    rw [neg_neg] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_coneF θ T0] with r hr
    have e : refl (refl r) = r := by ext i; fin_cases i <;> simp [refl, pt]
    rw [Dp_refl (by rw [e]; exact h.db2 hr), e]

end RH.GravityLaw.Gowdy
