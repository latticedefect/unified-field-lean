import Vendor.Whole.Dec28.HopfLink.Flat
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The linking number is half the signed crossings

Tom, 2026-12-29: "Prove the crossing count".

* `Drawing γ δ t u`: two closed curves, with corners or not, seen from above. The first goes over or under the second at the times `(t i, u i)` and nowhere else, finitely many, each a clean crossing away from the corners.
* `crossSign`: the sign of a crossing, from the height of the first curve over the second and the way the one crosses the other.
* **`Drawing.crossing_count`**: `gaussLink = ½ Σ sign`. The curves are pressed flat, which does not change the integral (`link_press`). Away from the crossings the element tends to zero; at each crossing a half is left (`crossing_half`).
* **`Drawing.signs_cancel`**: without the heights the signs add up to zero, so **`Drawing.even_crossings`** two closed curves in the plane cross an even number of times; and **`Drawing.over_count`**: it is enough to add up the crossings where
  the first curve is on top, with whole signs.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HopfLink

open Set MeasureTheory Filter Topology Matrix
open scoped NNReal

/-- The sign of a crossing. -/
def crossSign (γ δ : ℝ → V3) (x y : ℝ) : ℝ := sgn ((γ x 2 - δ y 2) * flatArea (deriv γ x) (deriv δ y))

/-! ## 1. The integral of the pressed curves over any period -/

theorem G_bounded {γ δ : ℝ → V3} (P : LPair γ δ) {l : ℝ} (hl : l ≠ 0) : ∃ C, ∀ z, ‖G γ δ l z‖ ≤ C := by
  have P' := P.press hl
  obtain ⟨ε, hε, hd⟩ := P'.dist
  obtain ⟨A, hA⟩ := P'.lip₁
  obtain ⟨B, hB⟩ := P'.lip₂
  refine ⟨6 * A * B / ε ^ 2, fun z => ?_⟩
  have a := norm_deriv_le_of_lipschitz (x₀ := z.1) hA
  have b := norm_deriv_le_of_lipschitz (x₀ := z.2) hB
  rw [deriv_press hl] at a b
  rw [Real.norm_eq_abs]
  exact W_bound hε (by rw [press_sub]; exact hd z.1 z.2) a b

theorem G_integrable {γ δ : ℝ → V3} (P : LPair γ δ) {l : ℝ} (hl : l ≠ 0) {s : Set (ℝ × ℝ)} {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hs : s ⊆ K) : IntegrableOn (G γ δ l) s (volume.prod volume) := by
  obtain ⟨C, hC⟩ := G_bounded P hl
  obtain ⟨_, h₁⟩ := P.lip₁
  obtain ⟨_, h₂⟩ := P.lip₂
  exact (Measure.integrableOn_of_bounded hK.measure_lt_top.ne (G_measurable h₁.continuous h₂.continuous l).aestronglyMeasurable (Eventually.of_forall hC)).mono_set hs

theorem G_periodic₁ {γ δ : ℝ → V3} (c : ∀ t, γ (t + 2 * Real.pi) = γ t) (l x y : ℝ) : G γ δ l (x + 2 * Real.pi, y) = G γ δ l (x, y) := by simp only [G, c, deriv_periodic c]
theorem G_periodic₂ {γ δ : ℝ → V3} (c : ∀ t, δ (t + 2 * Real.pi) = δ t) (l x y : ℝ) : G γ δ l (x, y + 2 * Real.pi) = G γ δ l (x, y) := by simp only [G, c, deriv_periodic c]

/-- The square of one period in each curve. -/
abbrev turn (a b : ℝ) : Set (ℝ × ℝ) := Icc a (a + 2 * Real.pi) ×ˢ Icc b (b + 2 * Real.pi)

theorem link_G {γ δ : ℝ → V3} (P : LPair γ δ) {l : ℝ} (hl : 0 < l) (a b : ℝ) : 4 * Real.pi * gaussLink γ δ = ∫ z in turn a b, G γ δ l z ∂(volume.prod volume) := by
  have hπ := Real.pi_pos
  have per : ∀ {f : ℝ → ℝ}, (∀ x, f (x + 2 * Real.pi) = f x) → ∀ c, ∫ x in (0 : ℝ)..2 * Real.pi, f x = ∫ x in c..c + 2 * Real.pi, f x := fun {f} hf c => by
    have := (show Function.Periodic f (2 * Real.pi) from hf).intervalIntegral_add_eq 0 c
    rwa [zero_add] at this
  have e : gaussLink γ δ = (4 * Real.pi)⁻¹ * ∫ x in a..a + 2 * Real.pi, ∫ y in b..b + 2 * Real.pi, G γ δ l (x, y) := by
    rw [← link_press P hl, gaussLink, ← per (fun x => by simp only [G_periodic₁ P.closed₁])]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [← per (fun y => G_periodic₂ P.closed₂ l x y)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [G, deriv_press hl.ne', press_sub]
  rw [e, setIntegral_prod _ (G_integrable P hl.ne' (isCompact_Icc.prod isCompact_Icc) Subset.rfl), intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

/-! ## 2. Adding up the crossings -/

theorem ball_box (p : ℝ × ℝ) (T : ℝ) : (fun z => p + z) ⁻¹' Metric.closedBall p T = box T := by
  ext z
  rw [mem_preimage, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le]
  rfl

theorem ball_integral (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (T : ℝ) : ∫ z in Metric.closedBall p T, g z ∂(volume.prod volume) = ∫ z in box T, g (p.1 + z.1, p.2 + z.2) ∂(volume.prod volume) := by
  have k := (measurePreserving_add_left ((volume : Measure ℝ).prod volume) p).setIntegral_preimage_emb (measurableEmbedding_addLeft p) g (Metric.closedBall p T)
  rw [ball_box] at k
  exact k.symm

theorem count_in {ι : Type*} [Fintype ι] {γ δ : ℝ → V3} (P : LPair γ δ) {a b : ℝ} {t u : ι → ℝ} (ht : ∀ i, t i ∈ Ioo a (a + 2 * Real.pi)) (hu : ∀ i, u i ∈ Ioo b (b + 2 * Real.pi))
    (s₁ : ∀ i, ContDiffAt ℝ 2 γ (t i)) (s₂ : ∀ i, ContDiffAt ℝ 2 δ (u i)) (e₀ : ∀ i, γ (t i) 0 = δ (u i) 0) (e₁ : ∀ i, γ (t i) 1 = δ (u i) 1) (clean : ∀ i, flatArea (deriv γ (t i)) (deriv δ (u i)) ≠ 0)
    (all : ∀ x ∈ Icc a (a + 2 * Real.pi), ∀ y ∈ Icc b (b + 2 * Real.pi), γ x 0 = δ y 0 → γ x 1 = δ y 1 → ∃ i, x = t i ∧ y = u i) (inj : ∀ i j, t i = t j → u i = u j → i = j) :
    4 * Real.pi * gaussLink γ δ = ∑ i, 2 * Real.pi * crossSign γ δ (t i) (u i) := by
  classical
  obtain ⟨A, h₁⟩ := P.lip₁
  obtain ⟨B, h₂⟩ := P.lip₂
  let p : ι → ℝ × ℝ := fun i => (t i, u i)
  have hz : ∀ i, γ (t i) 2 ≠ δ (u i) 2 := fun i h => P.apart (t i) (u i) (by funext k; fin_cases k; exacts [e₀ i, e₁ i, h])
  choose η hη half using fun i => crossing_half (s₁ i) (s₂ i) h₁.continuous h₂.continuous (e₀ i) (e₁ i) (hz i) (clean i)
  -- the size of the squares round the crossings
  have less : ∀ {c : ℝ}, 0 < c → ∀ᶠ T in 𝓝[>] (0 : ℝ), T < c := fun hc => nhdsWithin_le_nhds (gt_mem_nhds hc)
  have q₁ : ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ i, T < η i := eventually_all.2 fun i => less (hη i)
  have q₂ : ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ i, T < t i - a ∧ T < a + 2 * Real.pi - t i ∧ T < u i - b ∧ T < b + 2 * Real.pi - u i := eventually_all.2 fun i =>
    (less (sub_pos.2 (ht i).1)).and ((less (sub_pos.2 (ht i).2)).and ((less (sub_pos.2 (hu i).1)).and (less (sub_pos.2 (hu i).2))))
  have q₃ : ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → T < dist (p i) (p j) / 2 := eventually_all.2 fun i => eventually_all.2 fun j => by
    by_cases h : i = j
    · exact Eventually.of_forall fun T k => absurd h k
    · filter_upwards [less (half_pos (dist_pos.2 fun k : p i = p j => h (inj i j (congrArg Prod.fst k) (congrArg Prod.snd k))))] with T hT _ using hT
  obtain ⟨T, hT0, hT1, hT2, hT3⟩ := ((show ∀ᶠ T in 𝓝[>] (0 : ℝ), 0 < T from self_mem_nhdsWithin).and (q₁.and (q₂.and q₃))).exists
  let U : Set (ℝ × ℝ) := ⋃ i, Metric.closedBall (p i) T
  have Uc : IsClosed U := isClosed_iUnion_of_finite fun i => Metric.isClosed_closedBall
  have QK : IsCompact (turn a b) := isCompact_Icc.prod isCompact_Icc
  have inQ : ∀ i, Metric.closedBall (p i) T ⊆ turn a b := fun i z hz => by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le] at hz
    obtain ⟨⟨z1, z2⟩, z3, z4⟩ := hz
    obtain ⟨k1, k2, k3, k4⟩ := hT2 i
    simp only [p] at z1 z2 z3 z4
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have UQ : U ⊆ turn a b := iUnion_subset inQ
  have dis : Pairwise (Function.onFun Disjoint fun i => Metric.closedBall (p i) T) := fun i j h => Metric.closedBall_disjoint_closedBall (by linarith [hT3 i j h])
  -- near the crossings
  have near' : ∀ i, Tendsto (fun l => ∫ z in Metric.closedBall (p i) T, G γ δ l z ∂(volume.prod volume)) (𝓝[>] 0) (𝓝 (2 * Real.pi * crossSign γ δ (t i) (u i))) := fun i => by
    simp only [ball_integral]
    refine half i T hT0 (hT1 i).le fun x y hx hy f₀ f₁ => ?_
    have m : (t i + x, u i + y) ∈ Metric.closedBall (p i) T := by
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, add_sub_cancel_left]; exact ⟨hx, hy⟩
    obtain ⟨m1, m2⟩ := inQ i m
    obtain ⟨j, j1, j2⟩ := all _ m1 _ m2 f₀ f₁
    have ij : i = j := by
      by_contra h
      have k := hT3 i j h
      have : dist (p i) (p j) ≤ T := by
        rw [show p j = (t i + x, u i + y) from Prod.ext j1.symm j2.symm, dist_comm]; exact m
      linarith
    subst ij
    exact ⟨by linarith, by linarith⟩
  -- away from them
  have away : Tendsto (fun l => ∫ z in turn a b \ U, G γ δ l z ∂(volume.prod volume)) (𝓝[>] 0) (𝓝 0) := by
    let K : Set (ℝ × ℝ) := turn a b ∩ {z | ∀ i, T ≤ dist z (p i)}
    have hK : IsCompact K := QK.inter_right (by
      rw [show {z : ℝ × ℝ | ∀ i, T ≤ dist z (p i)} = ⋂ i, {z | T ≤ dist z (p i)} by ext z; simp]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_id.dist continuous_const))
    have c0 : ∀ k, Continuous fun z : ℝ × ℝ => γ z.1 k - δ z.2 k := fun k => ((continuous_apply k).comp (h₁.continuous.comp continuous_fst)).sub ((continuous_apply k).comp (h₂.continuous.comp continuous_snd))
    obtain ⟨c, hc, hf⟩ := hK.exists_forall_le' (f := fun z : ℝ × ℝ => (γ z.1 0 - δ z.2 0) ^ 2 + (γ z.1 1 - δ z.2 1) ^ 2) (((c0 0).pow 2).add ((c0 1).pow 2)).continuousOn (a := 0) fun z hz => by
      by_contra h
      have s0 := sq_nonneg (γ z.1 0 - δ z.2 0)
      have s1 := sq_nonneg (γ z.1 1 - δ z.2 1)
      have r0 : γ z.1 0 - δ z.2 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have r1 : γ z.1 1 - δ z.2 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      obtain ⟨i, i1, i2⟩ := all z.1 hz.1.1 z.2 hz.1.2 (sub_eq_zero.1 r0) (sub_eq_zero.1 r1)
      have k := hz.2 i
      rw [show z = p i from Prod.ext i1 i2, dist_self] at k
      linarith
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun z : ℝ × ℝ => γ z.1 - δ z.2) ((h₁.continuous.comp continuous_fst).sub (h₂.continuous.comp continuous_snd)).continuousOn
    have sub : turn a b \ U ⊆ K := fun z hz => ⟨hz.1, fun i => not_lt.1 fun h => hz.2 (mem_iUnion.2 ⟨i, h.le⟩)⟩
    let C : ℝ := 6 * (|M| * A * B) / √c ^ 3
    have bd : ∀ l, 0 < l → ‖∫ z in turn a b \ U, G γ δ l z ∂(volume.prod volume)‖ ≤ l * C * ((volume : Measure ℝ).prod volume).real (turn a b \ U) := fun l hl => by
      refine norm_setIntegral_le_of_norm_le_const ((measure_mono sdiff_subset).trans_lt QK.measure_lt_top) fun z hz => ?_
      have zK := sub hz
      have n : √c ≤ √(nsq (press l (γ z.1 - δ z.2))) := Real.sqrt_le_sqrt ((hf z zK).trans (by simp only [nsq, press, cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons, Pi.sub_apply]; nlinarith [sq_nonneg (l * (γ z.1 2 - δ z.2 2))]))
      have n0 : 0 < √c := Real.sqrt_pos.2 hc
      rw [Real.norm_eq_abs, G, W, det3_press, abs_div, abs_mul, abs_of_pos hl, abs_of_pos (pow_pos (n0.trans_le n) 3)]
      calc l * |det3 (γ z.1 - δ z.2) (deriv γ z.1) (deriv δ z.2)| / √(nsq (press l (γ z.1 - δ z.2))) ^ 3 ≤ l * (6 * (|M| * A * B)) / √c ^ 3 := by
            gcongr
            exact (det3_le _ _ _).trans (by gcongr; exacts [(hM z zK).trans (le_abs_self M), norm_deriv_le_of_lipschitz h₁, norm_deriv_le_of_lipschitz h₂])
        _ = l * C := by simp only [C]; ring
    refine squeeze_zero_norm' (a := fun l => l * C * ((volume : Measure ℝ).prod volume).real (turn a b \ U)) (by filter_upwards [self_mem_nhdsWithin] with l hl using bd l hl) ?_
    have : Continuous fun l : ℝ => l * C * ((volume : Measure ℝ).prod volume).real (turn a b \ U) := by fun_prop
    have k := this.tendsto 0
    simp only [zero_mul] at k
    exact k.mono_left nhdsWithin_le_nhds
  -- together
  have lim := away.add (tendsto_finsetSum Finset.univ fun i _ => near' i)
  rw [zero_add] at lim
  refine tendsto_nhds_unique (tendsto_const_nhds (f := 𝓝[>] (0 : ℝ))) (lim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with l hl
  have hl0 : l ≠ 0 := ne_of_gt hl
  rw [link_G P hl a b, ← integral_iUnion_fintype (fun i => Metric.isClosed_closedBall.measurableSet) dis fun i => G_integrable P hl0 QK (inQ i),
    ← setIntegral_union disjoint_sdiff_left Uc.measurableSet (G_integrable P hl0 QK sdiff_subset) (G_integrable P hl0 QK UQ), sdiff_union_of_subset UQ]

/-! ## 3. The drawing -/

/-- Two closed curves, with corners or not, seen from above, with finitely many crossings, all clean and away from the corners. -/
structure Drawing {ι : Type*} (γ δ : ℝ → V3) (t u : ι → ℝ) : Prop extends LPair γ δ where
  smooth₁ : ∀ i, ContDiffAt ℝ 2 γ (t i)
  smooth₂ : ∀ i, ContDiffAt ℝ 2 δ (u i)
  over₀ : ∀ i, γ (t i) 0 = δ (u i) 0
  over₁ : ∀ i, γ (t i) 1 = δ (u i) 1
  clean : ∀ i, flatArea (deriv γ (t i)) (deriv δ (u i)) ≠ 0
  all : ∀ x y, γ x 0 = δ y 0 → γ x 1 = δ y 1 → ∃ (i : ι) (m n : ℤ), x = t i + m * (2 * Real.pi) ∧ y = u i + n * (2 * Real.pi)
  once : ∀ (i j : ι) (m n : ℤ), t i = t j + m * (2 * Real.pi) → u i = u j + n * (2 * Real.pi) → i = j

/-- A period that starts at none of the crossings. -/
theorem base {ι : Type*} [Countable ι] (t : ι → ℝ) : ∃ a, ∀ i, ∃ m : ℤ, t i + m * (2 * Real.pi) ∈ Ioo a (a + 2 * Real.pi) := by
  obtain ⟨a, ha⟩ := ((countable_range fun q : ι × ℤ => t q.1 + q.2 * (2 * Real.pi)).dense_compl ℝ).nonempty
  refine ⟨a, fun i => ?_⟩
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos (t i) a
  rw [zsmul_eq_mul] at hm
  refine ⟨m, hm.1, lt_of_le_of_ne hm.2 fun h => ha ⟨(i, m - 1), ?_⟩⟩
  push_cast; linarith

theorem smooth_turns {γ : ℝ → V3} (c : ∀ t, γ (t + 2 * Real.pi) = γ t) {t : ℝ} (h : ContDiffAt ℝ 2 γ t) (m : ℤ) : ContDiffAt ℝ 2 γ (t + m * (2 * Real.pi)) := by
  have tr : ContDiff ℝ 2 fun x : ℝ => x + ((-m : ℤ) : ℝ) * (2 * Real.pi) := contDiff_id.add contDiff_const
  have k := ContDiffAt.comp (t + m * (2 * Real.pi)) (g := γ) (f := fun x : ℝ => x + ((-m : ℤ) : ℝ) * (2 * Real.pi)) (by convert h using 1; push_cast; ring) tr.contDiffAt
  exact k.congr_of_eventuallyEq (Eventually.of_forall fun x => (turns c (-m) x).symm)

/-- In one period a point is met once. -/
theorem same_turn {a x y : ℝ} {m : ℤ} (hx : x ∈ Icc a (a + 2 * Real.pi)) (hy : y ∈ Ioo a (a + 2 * Real.pi)) (h : x = y + m * (2 * Real.pi)) : x = y := by
  have hπ := Real.two_pi_pos
  have k : |(m : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast k)
  rw [h, this]; simp

namespace Drawing

variable {ι : Type*} [Fintype ι] {γ δ : ℝ → V3} {t u : ι → ℝ} (D : Drawing γ δ t u)
include D

/-- **The linking number is half the signed crossings of the drawing.** -/
theorem crossing_count : gaussLink γ δ = (∑ i, crossSign γ δ (t i) (u i)) / 2 := by
  have hπ := Real.pi_pos
  obtain ⟨a, ha⟩ := base t
  obtain ⟨b, hb⟩ := base u
  choose m hm using ha
  choose n hn using hb
  have c₁ := D.closed₁
  have c₂ := D.closed₂
  have k := count_in D.toLPair (t := fun i => t i + m i * (2 * Real.pi)) (u := fun i => u i + n i * (2 * Real.pi)) hm hn (fun i => smooth_turns c₁ (D.smooth₁ i) _) (fun i => smooth_turns c₂ (D.smooth₂ i) _)
    (fun i => by rw [turns c₁, turns c₂]; exact D.over₀ i) (fun i => by rw [turns c₁, turns c₂]; exact D.over₁ i) (fun i => by rw [turns (deriv_periodic c₁), turns (deriv_periodic c₂)]; exact D.clean i)
    (fun x hx y hy e₀ e₁ => by
      obtain ⟨i, p, q, h1, h2⟩ := D.all x y e₀ e₁
      exact ⟨i, same_turn (m := p - m i) hx (hm i) (by rw [h1]; push_cast; ring), same_turn (m := q - n i) hy (hn i) (by rw [h2]; push_cast; ring)⟩)
    (fun i j h1 h2 => D.once i j (m j - m i) (n j - n i) (by push_cast; linarith) (by push_cast; linarith))
  have e : ∀ i, crossSign γ δ (t i + m i * (2 * Real.pi)) (u i + n i * (2 * Real.pi)) = crossSign γ δ (t i) (u i) := fun i => by
    simp only [crossSign, turns c₁, turns c₂, turns (deriv_periodic c₁), turns (deriv_periodic c₂)]
  simp only [e] at k
  rw [← Finset.mul_sum] at k
  have : 2 * Real.pi * (2 * gaussLink γ δ - ∑ i, crossSign γ δ (t i) (u i)) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (by positivity)
  · linarith

end Drawing

/-! ## 4. Only the crossings where the first curve is on top -/

theorem link_small {γ δ : ℝ → V3} {C : ℝ} (h : ∀ x y, |W (γ x - δ y) (deriv γ x) (deriv δ y)| ≤ C) : |gaussLink γ δ| ≤ Real.pi * C := by
  have hπ := Real.pi_pos
  have i1 : ∀ x, ‖∫ y in (0 : ℝ)..2 * Real.pi, W (γ x - δ y) (deriv γ x) (deriv δ y)‖ ≤ C * |2 * Real.pi - 0| := fun x => intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => h x y
  have i2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (f := fun x => ∫ y in (0 : ℝ)..2 * Real.pi, W (γ x - δ y) (deriv γ x) (deriv δ y)) fun x _ => i1 x
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at i2
  rw [gaussLink, abs_mul, abs_of_pos (by positivity : 0 < (4 * Real.pi)⁻¹)]
  calc (4 * Real.pi)⁻¹ * _ ≤ (4 * Real.pi)⁻¹ * (C * (2 * Real.pi) * (2 * Real.pi)) := by gcongr
    _ = Real.pi * C := by field_simp; ring

/-- The curve lifted by `h`. -/
def lift (δ : ℝ → V3) (h y : ℝ) : V3 := δ y + ![0, 0, h]

theorem deriv_lift (δ : ℝ → V3) (h y : ℝ) : deriv (lift δ h) y = deriv δ y := deriv_add_const _

/-- **Lifted high enough, the second curve is not linked with the first.** -/
theorem lifted {γ δ : ℝ → V3} (P : LPair γ δ) : ∃ h, (∀ x y, γ x 2 < lift δ h y 2) ∧ gaussLink γ (lift δ h) = 0 := by
  have hπ := Real.pi_pos
  obtain ⟨A, h₁⟩ := P.lip₁
  obtain ⟨B, h₂⟩ := P.lip₂
  have bound : ∀ {γ : ℝ → V3}, Continuous γ → (∀ t, γ (t + 2 * Real.pi) = γ t) → ∃ M, ∀ t, ‖γ t‖ ≤ M := fun {γ} hγ c => by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn hγ.continuousOn
    exact ⟨M, fun t => by obtain ⟨s, hs, e⟩ := back c t; rw [e]; exact hM s hs⟩
  obtain ⟨M, hM⟩ := bound h₁.continuous P.closed₁
  obtain ⟨N, hN⟩ := bound h₂.continuous P.closed₂
  let E : ℝ := Real.pi * (6 * A * B) + 1
  have hE : 1 ≤ E := by have : 0 ≤ Real.pi * (6 * A * B) := by positivity
                        simp only [E]; linarith
  have up : ∀ x y, E ≤ lift δ (M + N + E) y 2 - γ x 2 := fun x y => by
    have a := (abs_le.1 ((coord_le (γ x) 2).trans (hM x))).2
    have b := (abs_le.1 ((coord_le (δ y) 2).trans (hN y))).1
    simp only [lift, Pi.add_apply, cons_val_two, tail_cons, head_cons]; linarith
  have dst : ∀ x y, E ≤ ‖γ x - lift δ (M + N + E) y‖ := fun x y => by
    have := coord_le (γ x - lift δ (M + N + E) y) 2
    rw [Pi.sub_apply, abs_sub_comm] at this
    exact ((up x y).trans (le_abs_self _)).trans this
  have lp : LipschitzWith B (lift δ (M + N + E)) := LipschitzWith.of_dist_le_mul fun x y => by rw [lift, lift, dist_add_right]; exact h₂.dist_le_mul x y
  have P' : LPair γ (lift δ (M + N + E)) := ⟨P.lip₁, ⟨B, lp⟩, P.closed₁, fun y => by rw [lift, P.closed₂]; rfl, fun x y e => by have := dst x y; rw [e, sub_self, norm_zero] at this; linarith⟩
  refine ⟨M + N + E, fun x y => by linarith [up x y], ?_⟩
  obtain ⟨k, hk⟩ := P'.gauss_whole_corners
  have b := link_small fun x y => W_bound (by linarith) (dst x y) (norm_deriv_le_of_lipschitz h₁) (norm_deriv_le_of_lipschitz lp)
  have b' : Real.pi * (6 * A * B / E ^ 2) < 1 := by
    rw [← mul_div_assoc, div_lt_one (by positivity)]
    have : E ≤ E ^ 2 := by nlinarith
    simp only [E] at this ⊢; linarith
  have : |k| < 1 := by
    have : |(k : ℝ)| < 1 := by rw [← hk]; exact b.trans_lt b'
    exact_mod_cast this
  rw [hk, Int.abs_lt_one_iff.1 this, Int.cast_zero]

theorem sgn_neg_mul {h X : ℝ} (hh : h < 0) (hX : X ≠ 0) : sgn (h * X) = -sgn X := by
  rw [sgn, sgn]
  rcases lt_or_gt_of_ne hX with k | k
  · rw [if_pos (mul_pos_of_neg_of_neg hh k), if_neg k.not_gt, neg_neg]
  · rw [if_neg (mul_neg_of_neg_of_pos hh k).not_gt, if_pos k]

theorem sgn_pos_mul {h X : ℝ} (hh : 0 < h) : sgn (h * X) = sgn X := by
  rw [sgn, sgn]; simp only [mul_pos_iff_of_pos_left hh]

namespace Drawing

variable {ι : Type*} [Fintype ι] {γ δ : ℝ → V3} {t u : ι → ℝ} (D : Drawing γ δ t u)
include D

/-- **Without the heights the signs cancel.** -/
theorem signs_cancel : ∑ i, sgn (flatArea (deriv γ (t i)) (deriv δ (u i))) = 0 := by
  obtain ⟨h, hh, h0⟩ := lifted D.toLPair
  have l0 : ∀ y, lift δ h y 0 = δ y 0 := fun y => by simp [lift]
  have l1 : ∀ y, lift δ h y 1 = δ y 1 := fun y => by simp [lift]
  have D' : Drawing γ (lift δ h) t u :=
    { lip₁ := D.lip₁
      lip₂ := by
        obtain ⟨B, h₂⟩ := D.lip₂
        exact ⟨B, LipschitzWith.of_dist_le_mul fun x y => by rw [lift, lift, dist_add_right]; exact h₂.dist_le_mul x y⟩
      closed₁ := D.closed₁
      closed₂ := fun y => by rw [lift, D.closed₂]; rfl
      apart := fun x y e => (hh x y).ne (congrFun e 2)
      smooth₁ := D.smooth₁
      smooth₂ := fun i => (D.smooth₂ i).add contDiffAt_const
      over₀ := fun i => by rw [l0]; exact D.over₀ i
      over₁ := fun i => by rw [l1]; exact D.over₁ i
      clean := fun i => by rw [deriv_lift]; exact D.clean i
      all := fun x y => by rw [l0, l1]; exact D.all x y
      once := D.once }
  have k := D'.crossing_count
  have e : ∀ i, crossSign γ (lift δ h) (t i) (u i) = -sgn (flatArea (deriv γ (t i)) (deriv δ (u i))) := fun i => by
    rw [crossSign, deriv_lift]; exact sgn_neg_mul (sub_neg.2 (hh _ _)) (D.clean i)
  simp only [h0, e, Finset.sum_neg_distrib] at k
  linarith

/-- **It is enough to add up the crossings where the first curve is on top**, each with its whole sign. -/
theorem over_count : gaussLink γ δ = ∑ i, if δ (u i) 2 < γ (t i) 2 then sgn (flatArea (deriv γ (t i)) (deriv δ (u i))) else 0 := by
  have k := D.crossing_count
  have s := D.signs_cancel
  have e : ∀ i, (if δ (u i) 2 < γ (t i) 2 then sgn (flatArea (deriv γ (t i)) (deriv δ (u i))) else 0) = (crossSign γ δ (t i) (u i) + sgn (flatArea (deriv γ (t i)) (deriv δ (u i)))) / 2 := fun i => by
    have hz : γ (t i) 2 ≠ δ (u i) 2 := fun h => D.apart (t i) (u i) (by funext k; fin_cases k; exacts [D.over₀ i, D.over₁ i, h])
    rcases lt_or_gt_of_ne hz with h | h
    · rw [if_neg h.not_gt, crossSign, sgn_neg_mul (sub_neg.2 h) (D.clean i)]; ring
    · rw [if_pos h, crossSign, sgn_pos_mul (sub_pos.2 h)]; ring
  simp only [e]
  rw [← Finset.sum_div, Finset.sum_add_distrib, s, add_zero, k]

/-- **Two closed curves in the plane cross an even number of times.** -/
theorem even_crossings : Even (Fintype.card ι) := by
  classical
  have s := D.signs_cancel
  have e : ∀ X : ℝ, sgn X = 2 * (if 0 < X then 1 else 0) - 1 := fun X => by rw [sgn]; split <;> norm_num
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at s
  refine ⟨(Finset.univ.filter fun i => 0 < flatArea (deriv γ (t i)) (deriv δ (u i))).card, ?_⟩
  have : (Fintype.card ι : ℝ) = 2 * ((Finset.univ.filter fun i => 0 < flatArea (deriv γ (t i)) (deriv δ (u i))).card : ℝ) := by linarith
  have : Fintype.card ι = 2 * (Finset.univ.filter fun i => 0 < flatArea (deriv γ (t i)) (deriv δ (u i))).card := by exact_mod_cast this
  omega

end Drawing

end RH.HopfLink
