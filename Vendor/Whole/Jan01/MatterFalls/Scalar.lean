import Vendor.Whole.Dec24.GravityLaw.Friedmann.Solutions

/-!
# A scalar field can hold up almost any universe

**In plain words.** Take one field with one number at each place, and give it a cost `V` that depends on that number. Ask which universes it can hold up. The answer is: every universe, for a while, near each moment where light rays are drawn together and not pushed apart. One chooses the history of the universe first, and then finds the field and its cost. So that a scalar field fits a universe says nothing about the universe. With the `SU(2)` field it is the other way round: it has no cost to choose, and it holds up only the universes whose curvature is `4Λ` (`RH.OneConstant.field_iff`).

* `scalarStress`: the stress `∂φ ∂φ − g (½ |∂φ|² + V(φ))` on any metric.
* `gather a K`: `2 (a′/a)² − a″/a + K`, half of what the curvature draws together along light.
* **`carries_iff`**: a field `f(η)` with the cost `V` and the metric `a² (−dη² + γ_K)` solve Einstein's equations exactly if `κ f′² = 2 · gather` and `κ V(f) = (a′² + a a″ + 2K a²)/a⁴ − Λ`.
* `gather_nonneg`: so `gather ≥ 0` is needed, when `κ > 0`.
* **`every_universe`**: and near a moment where `gather > 0` it is enough: for every `Λ`, every `K` and every `κ > 0` there are a field and a cost, with a slope at every value taken.
* **`scalar_wave`**: the field then obeys its own equation `f″ + 2 (a′/a) f′ + a² V′(f) = 0`; it is not asked for.

**What it is not.** One field, the same at every place, for a short time. Whether the cost that is found is bounded below or is the cost of any field in nature is not asked. Where `gather = 0` at the moment itself nothing is said. The fact is known in cosmology as reconstruction of the potential (Ellis and Madsen 1991).

Lead: `MassCosmos`, `StablePotential` of github.com/emad-ii/physics, pull request 10, where one cost is made for one solution.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MatterFalls

open Set Filter Topology RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Friedmann

/-- The stress of a field `φ` with the cost `V`. -/
def scalarStress (g : MetricField 4) (φ : Coord 4 → ℝ) (V : ℝ → ℝ) (p : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun k j => coordPartial k φ p * coordPartial j φ p - g p k j * (1 / 2 * ∑ α, ∑ β, inverseMetric g p α β * (coordPartial α φ p * coordPartial β φ p) + V (φ p))

variable {a f V : ℝ → ℝ} {I : Set ℝ} {K Λ κ : ℝ}

/-- Half of what the curvature draws together along light. -/
def gather (a : ℝ → ℝ) (K t : ℝ) : ℝ := 2 * (deriv a t / a t) ^ 2 - deriv (deriv a) t / a t + K

/-- What the cost has to be. -/
def need (a : ℝ → ℝ) (K Λ t : ℝ) : ℝ := (deriv a t ^ 2 + a t * deriv (deriv a) t + 2 * K * a t ^ 2) / a t ^ 4 - Λ

/-- **A universe held up by a scalar field** with the cost `V`. -/
structure Carries (Λ κ K : ℝ) (a f V : ℝ → ℝ) (I : Set ℝ) : Prop where
  scale : IsScale a I
  einstein : EinsteinEquation (flrw a K) Λ κ (scalarStress (flrw a K) (fun p => f (p 0)) V) (slab I K)

theorem scalarStress_flrw {p : Coord 4} (ha : a (p 0) ≠ 0) (hw : chart K p ≠ 0) (k j : Fin 4) :
    scalarStress (flrw a K) (fun p => f (p 0)) V p k j = if k = j then if k = 0 then deriv f (p 0) ^ 2 / 2 + a (p 0) ^ 2 * V (f (p 0)) else (deriv f (p 0) ^ 2 / (2 * a (p 0) ^ 2) - V (f (p 0))) * (a (p 0) ^ 2 / chart K p ^ 2) else 0 := by
  have d : ∀ i : Fin 4, coordPartial i (fun p : Coord 4 => f (p 0)) p = if i = 0 then deriv f (p 0) else 0 := fun i => coordPartial_coord_fun f i 0 p
  have s : ∑ α, ∑ β, inverseMetric (flrw a K) p α β * (coordPartial α (fun p : Coord 4 => f (p 0)) p * coordPartial β (fun p : Coord 4 => f (p 0)) p) = -(deriv f (p 0) ^ 2 / a (p 0) ^ 2) := by
    simp only [d, inverseMetric_flrw ha hw, Fin.sum_univ_four]; simp; field_simp
  rw [scalarStress, Matrix.of_apply, s, d, d, flrw_apply]
  by_cases h : k = j
  · subst h
    by_cases h0 : k = 0
    · subst h0; simp; field_simp; ring
    · simp only [if_true, h0, if_false]; field_simp; ring
  · by_cases h0 : k = 0
    · subst h0; simp [h, Ne.symm h]
    · simp [h, h0]

/-- **The equations are two**: the speed of the field, and its cost along the way. -/
theorem carries_iff (_hκ : κ ≠ 0) : Carries Λ κ K a f V I ↔ IsScale a I ∧ ∀ t ∈ I, κ * deriv f t ^ 2 = 2 * gather a K t ∧ κ * V (f t) = need a K Λ t := by
  have at_p : ∀ (_ : IsScale a I) (p : Coord 4), p ∈ slab I K → ((∀ k j, einsteinTensor (flrw a K) k j p + Λ * flrw a K p k j = κ * scalarStress (flrw a K) (fun p => f (p 0)) V p k j) ↔
      κ * deriv f (p 0) ^ 2 = 2 * gather a K (p 0) ∧ κ * V (f (p 0)) = need a K Λ (p 0)) := fun hs p hp => by
    have ha := hs.ne_zero _ hp.1
    have hw := hp.2
    simp only [einsteinTensor_flrw (hs.at hp.1) ha hw, flrw_apply, scalarStress_flrw ha hw, gather, need]
    generalize deriv (deriv a) (p 0) = A2
    generalize deriv a (p 0) = A1
    generalize deriv f (p 0) = D
    generalize V (f (p 0)) = v
    generalize chart K p = w at hw ⊢
    generalize a (p 0) = A at ha ⊢
    constructor
    · intro h
      have h0 := h 0 0
      have h1 := h 1 1
      simp only [if_true, one_ne_zero, if_false] at h0 h1
      field_simp at h0 h1
      constructor
      · field_simp; linear_combination -(h0 + h1) / 2
      · field_simp; linear_combination -(h0 - h1) / 4
    · rintro ⟨h0, h1⟩ k j
      field_simp at h0 h1
      by_cases hkj : k = j
      · subst hkj
        by_cases hk : k = 0
        · simp only [if_true, hk]; field_simp; linear_combination -(h0 + 2 * h1)
        · simp only [if_true, hk, if_false]; field_simp; linear_combination -(h0 - 2 * h1)
      · simp [hkj]
  constructor
  · rintro ⟨hs, hE⟩
    exact ⟨hs, fun t ht => by simpa using (at_p hs _ (slab_origin ht K)).1 (hE _ (slab_origin ht K))⟩
  · rintro ⟨hs, h⟩
    exact ⟨hs, fun p hp => (at_p hs p hp).2 (h _ hp.1)⟩

/-- **What a scalar field holds up draws light together.** -/
theorem gather_nonneg (hκ : 0 < κ) (h : Carries Λ κ K a f V I) {t : ℝ} (ht : t ∈ I) : 0 ≤ gather a K t := by
  have := (((carries_iff hκ.ne').1 h).2 t ht).1
  have : 0 ≤ κ * deriv f t ^ 2 := by positivity
  linarith

/-- A function with a positive slope on an open interval has a way back, with a slope. -/
theorem way_back {J : Set ℝ} (hJ : IsOpen J) (hc : J.OrdConnected) {h : ℝ → ℝ} (hd : ∀ t ∈ J, HasDerivAt f (h t) t) (hp : ∀ t ∈ J, 0 < h t) : ∃ b : ℝ → ℝ, ∀ t ∈ J, b (f t) = t ∧ HasDerivAt b (h t)⁻¹ (f t) := by
  have mono : StrictMonoOn f J := by
    refine strictMonoOn_of_deriv_pos hc.convex (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(hd t (interior_subset ht)).deriv]; exact hp t (interior_subset ht)
  have left : ∀ t ∈ J, Function.invFunOn f J (f t) = t := fun t ht => mono.injOn.leftInvOn_invFunOn ht
  have img : ∀ t ∈ J, f '' J ∈ 𝓝 (f t) := fun t ht => by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hJ t ht
    have m1 : t - δ / 2 ∈ J := hb (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩)
    have m2 : t + δ / 2 ∈ J := hb (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩)
    have sub : Icc (t - δ / 2) (t + δ / 2) ⊆ J := hc.out m1 m2
    refine mem_of_superset (Icc_mem_nhds (mono m1 ht (by linarith)) (mono ht m2 (by linarith))) ?_
    exact (intermediate_value_Icc (by linarith) fun s hs => (hd s (sub hs)).continuousAt.continuousWithinAt).trans (image_mono sub)
  refine ⟨Function.invFunOn f J, fun t ht => ⟨left t ht, ?_⟩⟩
  have mono' : StrictMonoOn (Function.invFunOn f J) (f '' J) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [left x hx, left y hy]; exact (mono.lt_iff_lt hx hy).1 hxy
  have cont : ContinuousAt (Function.invFunOn f J) (f t) := by
    refine mono'.continuousAt_of_image_mem_nhds (img t ht) ?_
    rw [left t ht]
    have : Function.invFunOn f J '' (f '' J) = J := by
      rw [image_image]; exact (image_congr fun x hx => left x hx).trans (image_id' J)
    rw [this]; exact hJ.mem_nhds ht
  refine HasDerivAt.of_local_left_inverse cont (by rw [left t ht]; exact hd t ht) (hp t ht).ne' ?_
  filter_upwards [img t ht] with y hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [left x hx]

/-- One derivative fewer. -/
theorem smooth_deriv {m k : WithTop ℕ∞} {t : ℝ} (h : ContDiffAt ℝ m a t) (hk : k + 1 ≤ m) : ContDiffAt ℝ k (deriv a) t := by
  rw [show deriv a = fun x => fderiv ℝ a x 1 from funext fun _ => rfl]
  exact (h.fderiv_right hk).clm_apply contDiffAt_const

/-- **Every universe is held up by some scalar field**, for a while near each moment where light is drawn together, with any `Λ`, and the cost has a slope at every value the field takes. -/
theorem every_universe (hκ : 0 < κ) (Λ K : ℝ) (ha : ContDiffOn ℝ 3 a I) (hI : IsOpen I) (h0 : ∀ t ∈ I, a t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hg : 0 < gather a K t₀) :
    ∃ f V : ℝ → ℝ, ∃ ε > 0, Ioo (t₀ - ε) (t₀ + ε) ⊆ I ∧ Carries Λ κ K a f V (Ioo (t₀ - ε) (t₀ + ε)) ∧ ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), DifferentiableAt ℝ (deriv f) t ∧ 0 < deriv f t ∧ DifferentiableAt ℝ V (f t) := by
  have c0 : ∀ t ∈ I, ContDiffAt ℝ 3 a t := fun t ht => ha.contDiffAt (hI.mem_nhds ht)
  have d1 : ∀ t ∈ I, ContDiffAt ℝ 2 (deriv a) t := fun t ht => smooth_deriv (c0 t ht) (by norm_num)
  have d2 : ∀ t ∈ I, ContDiffAt ℝ 1 (deriv (deriv a)) t := fun t ht => smooth_deriv (d1 t ht) (by norm_num)
  have g1 : ∀ t ∈ I, ContDiffAt ℝ 1 (gather a K) t := fun t ht => by
    unfold gather
    exact ((contDiffAt_const.mul ((((d1 t ht).of_le (by norm_num)).div ((c0 t ht).of_le (by norm_num)) (h0 t ht)).pow 2)).sub ((d2 t ht).div ((c0 t ht).of_le (by norm_num)) (h0 t ht))).add contDiffAt_const
  have n1 : ∀ t ∈ I, DifferentiableAt ℝ (need a K Λ) t := fun t ht => by
    have e0 := (c0 t ht).differentiableAt (by norm_num)
    have e1 := (d1 t ht).differentiableAt (by norm_num)
    have e2 := (d2 t ht).differentiableAt (by norm_num)
    unfold need
    exact ((((e1.pow 2).add (e0.mul e2)).add ((e0.pow 2).const_mul _)).div (e0.pow 4) (pow_ne_zero 4 (h0 t ht))).sub_const _
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem (hI.mem_nhds ht₀) ((g1 t₀ ht₀).continuousAt.eventually (lt_mem_nhds hg)))
  rw [Real.ball_eq_Ioo] at hb
  let J := Ioo (t₀ - ε) (t₀ + ε)
  have jI : J ⊆ I := fun t ht => (hb ht).1
  have jg : ∀ t ∈ J, 0 < gather a K t := fun t ht => (hb ht).2
  let h : ℝ → ℝ := fun t => √(2 * gather a K t / κ)
  have hh : ∀ t ∈ J, 0 < h t := fun t ht => Real.sqrt_pos.2 (by have := jg t ht; positivity)
  have hd : ∀ t ∈ J, DifferentiableAt ℝ h t := fun t ht => by
    have := jg t ht
    exact ((((g1 t (jI ht)).differentiableAt (by norm_num)).const_mul 2).div_const κ).sqrt (by positivity)
  have hcont : ContinuousOn h J := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have m0 : t₀ ∈ J := ⟨by linarith, by linarith⟩
  have df : ∀ t ∈ J, HasDerivAt (fun t => ∫ s in t₀..t, h s) (h t) t := fun t ht => by
    have sub : uIcc t₀ t ⊆ J := (ordConnected_Ioo).uIcc_subset m0 ht
    exact intervalIntegral.integral_hasDerivAt_right (hcont.mono sub).intervalIntegrable (hcont.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hd t ht).continuousAt
  obtain ⟨b, hbk⟩ := way_back isOpen_Ioo ordConnected_Ioo df hh
  have ev : ∀ t ∈ J, deriv (fun t => ∫ s in t₀..t, h s) =ᶠ[𝓝 t] h := fun t ht => eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => (df s hs).deriv
  refine ⟨fun t => ∫ s in t₀..t, h s, fun y => need a K Λ (b y) / κ, ε, hε, jI, (carries_iff hκ.ne').2 ⟨⟨isOpen_Ioo, (ha.mono jI).of_le (by norm_num), fun t ht => h0 t (jI ht)⟩, fun t ht => ⟨?_, ?_⟩⟩, fun t ht => ⟨(hd t ht).congr_of_eventuallyEq (ev t ht), ?_, ?_⟩⟩
  · rw [(df t ht).deriv, Real.sq_sqrt (by have := jg t ht; positivity)]; field_simp
  · show κ * (need a K Λ (b (∫ s in t₀..t, h s)) / κ) = _
    rw [(hbk t ht).1]; field_simp
  · rw [(df t ht).deriv]; exact hh t ht
  · have e := (hbk t ht).2.differentiableAt
    have := n1 t (jI ht)
    rw [← (hbk t ht).1] at this
    exact (this.comp _ e).div_const κ

/-- **The field obeys its own equation** where it moves; Einstein's equations ask it. -/
theorem scalar_wave (hκ : κ ≠ 0) (h : Carries Λ κ K a f V I) (ha : ContDiffOn ℝ 3 a I) {t : ℝ} (ht : t ∈ I) (hf : DifferentiableAt ℝ (deriv f) t) (hf0 : deriv f t ≠ 0) (hV : DifferentiableAt ℝ V (f t)) :
    deriv (deriv f) t + 2 * (deriv a t / a t) * deriv f t + a t ^ 2 * deriv V (f t) = 0 := by
  obtain ⟨hs, hE⟩ := (carries_iff hκ).1 h
  have h0 := hs.ne_zero t ht
  have c0 : ContDiffAt ℝ 3 a t := ha.contDiffAt (hs.isOpen.mem_nhds ht)
  have e0 := (c0.differentiableAt (by norm_num)).hasDerivAt
  have s1 : ContDiffAt ℝ 2 (deriv a) t := smooth_deriv c0 (by norm_num)
  have e1 := (s1.differentiableAt (by norm_num)).hasDerivAt
  have e2 := ((smooth_deriv (k := 1) s1 (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have near : ∀ᶠ s in 𝓝 t, s ∈ I := hs.isOpen.mem_nhds ht
  have df : HasDerivAt f (deriv f t) t := (differentiableAt_of_deriv_ne_zero hf0).hasDerivAt
  have l1 := ((hf.hasDerivAt.fun_pow 2).const_mul κ).unique ((((((e1.fun_div e0 h0).fun_pow 2).const_mul 2).fun_sub (e2.fun_div e0 h0)).add_const K |>.const_mul 2).congr_of_eventuallyEq (near.mono fun s hs => (hE s hs).1))
  have l2 := ((hV.hasDerivAt.comp t df).const_mul κ).unique (((((e1.fun_pow 2).fun_add (e0.fun_mul e2)).fun_add ((e0.fun_pow 2).const_mul (2 * K))).fun_div (e0.fun_pow 4) (pow_ne_zero 4 h0) |>.sub_const Λ).congr_of_eventuallyEq (near.mono fun s hs => (hE s hs).2))
  have k1 := (hE t ht).1
  rw [gather] at k1
  generalize deriv (deriv (deriv a)) t = A3 at l1 l2
  generalize deriv (deriv a) t = A2 at l1 l2 k1
  generalize deriv a t = A1 at l1 l2 k1 ⊢
  generalize deriv (deriv f) t = F2 at l1 ⊢
  generalize deriv V (f t) = W at l2 ⊢
  generalize deriv f t = F1 at l1 l2 k1 hf0 ⊢
  generalize a t = A at h0 l1 l2 k1 ⊢
  have key : κ * F1 * (F2 + 2 * (A1 / A) * F1 + A ^ 2 * W) = 0 := by
    have r1 : κ * F1 * F2 = 1 / 2 * (κ * (2 * F1 ^ (2 - 1) * F2)) := by norm_num; ring
    have r2 : κ * F1 * (A ^ 2 * W) = A ^ 2 * (κ * (W * F1)) := by ring
    have r3 : κ * F1 * (2 * (A1 / A) * F1) = 2 * (A1 / A) * (κ * F1 ^ 2) := by ring
    rw [mul_add, mul_add, r1, r2, r3, k1]
    push_cast at l1 l2
    rw [l1, l2]
    field_simp
    ring
  exact (mul_eq_zero.1 key).resolve_left (mul_ne_zero hκ hf0)

end RH.MatterFalls
