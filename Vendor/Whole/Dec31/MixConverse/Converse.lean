import Vendor.Whole.Dec31.MixConverse.Law
import Vendor.Whole.Dec31.UniverseMix.UniverseMix
import Vendor.Whole.Dec31.RipplesLight.RootIILight

/-!
# What follows a mixture of metrics follows solutions: the converse for mixtures

Tom, 2026-12-31: "Converse for mixtures". `RH.UniverseMix.rootII_mix`: every finite probability on universes is followed by pure states. Here is the other direction, and the two together. No hypothesis.

* `FollowsJoint`: unit states of bounded energy in which, at every time, the means of all products of fields tend to those of a mixture of metrics. One field at a time (`FollowsMix`) is not enough to know a mixture.
* `superposition_joint`: superpositions of states that follow different metrics do this.
* **`only_mix`**: if states of bounded energy follow a finite mixture of periodic metrics of class `C²` in the table, then **every metric of positive weight solves Einstein's field equations**, each by itself. The metrics may meet, or be the same for a while.
* **`rootII_mixtures`**: on the lattices of `rootIIJoint`, the finite mixtures that are followed are exactly those of metrics that solve Einstein's equations with streams of light.

**Why it is not an average.** The law for the whole state says only that the mean of the laws is zero. But a state can be cut, at one time, round one of the metrics (`Law.lean`). The cut costs the energy of the state between the metrics, and nothing of the state is there. So each part moves by itself.

**Not here.** Infinite mixtures. That the limit of any states of bounded energy is a mixture of metrics at all: here the limit is given as a finite mixture of metrics of class `C²` that stay in the table.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.MixConverse

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit RH.GravityLaw.EinsteinLimit RH.UniverseMix RH.RipplesLight
open RH.GravityLaw.Gowdy (late waveP waveQ FieldEquations)
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## 1. Joint fields -/

section joint
variable {κ : Type*} {T : WaveSystem κ} {L : ℝ} {f : ℕ → Obs} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {N : ℝ → ℕ} {τ₀ τ₁ : ℝ}

/-- The product of the exponentials of fields at one time. -/
def WL (T : WaveSystem κ) (L : ℝ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (N : ℝ → ℕ) (ħ τ : ℝ) (l : List (ℕ × Test L)) (x : HN (N ħ + 1)) : HN (N ħ + 1) := l.foldr (fun a y => WW T L f V N ħ τ a.1 a.2 y) x

/-- Its value on a metric. -/
def phases (L : ℝ) (f : ℕ → Obs) (τ : ℝ) (l : List (ℕ × Test L)) (P P' : Coord 2 → ℝ) : ℂ := (l.map fun a => phase L f τ a.1 a.2 P P').prod

/-- **States that follow a mixture, in all fields together**: unit states of bounded energy in which at every time the mean of every product of fields tends to its mean over the metrics with the weights `w`. -/
structure FollowsJoint (T : WaveSystem κ) (L : ℝ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (N : ℝ → ℕ) {ι : Type*} [Fintype ι] (x : ∀ ħ, HN (N ħ + 1)) (w : ι → ℝ) (P P' : ι → Coord 2 → ℝ) (τ₀ τ₁ : ℝ) : Prop where
  unit : ∀ ħ, 0 < ħ → ‖x ħ‖ = 1
  energy : ∃ E : ℝ, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ τ ∈ Icc τ₀ τ₁, EnergyLe T L ħ (N ħ) τ E (V ħ (N ħ) τ 0 (x ħ))
  fields : ∀ τ ∈ Icc τ₀ τ₁, ∀ l : List (ℕ × Test L), Tendsto (fun ħ => ⟪x ħ, WL T L f V N ħ τ l (x ħ)⟫_ℂ) (𝓝[>] 0) (𝓝 (∑ i, (w i : ℂ) * phases L f τ l (P i) (P' i)))

variable {ι : Type*} [Fintype ι]

/-- In particular in every field by itself. -/
theorem FollowsJoint.mix {x : ∀ ħ, HN (N ħ + 1)} {w : ι → ℝ} {P P' : ι → Coord 2 → ℝ} (h : FollowsJoint T L f V N x w P P' τ₀ τ₁) : FollowsMix T L f V N x w P P' τ₀ τ₁ :=
  ⟨h.unit, h.energy, fun τ hτ v k => by simpa [WL, phases] using h.fields τ hτ [(v, k)]⟩

theorem WL_add (ħ τ : ℝ) (l : List (ℕ × Test L)) (x y : HN (N ħ + 1)) : WL T L f V N ħ τ l (x + y) = WL T L f V N ħ τ l x + WL T L f V N ħ τ l y := by
  induction l with
  | nil => rfl
  | cons a l ih => show WW T L f V N ħ τ a.1 a.2 _ = _; rw [show List.foldr _ _ l = WL T L f V N ħ τ l (x + y) from rfl, ih, map_add]; rfl
theorem WL_smul (ħ τ : ℝ) (l : List (ℕ × Test L)) (c : ℂ) (x : HN (N ħ + 1)) : WL T L f V N ħ τ l (c • x) = c • WL T L f V N ħ τ l x := by
  induction l with
  | nil => rfl
  | cons a l ih => show WW T L f V N ħ τ a.1 a.2 _ = _; rw [show List.foldr _ _ l = WL T L f V N ħ τ l (c • x) from rfl, ih, map_smul]; rfl
theorem WL_sum {J : Type*} (s : Finset J) (ħ τ : ℝ) (l : List (ℕ × Test L)) (x : J → HN (N ħ + 1)) : WL T L f V N ħ τ l (∑ j ∈ s, x j) = ∑ j ∈ s, WL T L f V N ħ τ l (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WL_smul (T := T) (f := f) (V := V) ħ τ l 0 (0 : HN (N ħ + 1))
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, WL_add, ih]

theorem phases_norm (τ : ℝ) (l : List (ℕ × Test L)) (P P' : Coord 2 → ℝ) : ‖phases L f τ l P P'‖ = 1 := by
  induction l with
  | nil => simp [phases]
  | cons a l ih => rw [phases, List.map_cons, List.prod_cons, norm_mul, RH.UniverseMix.norm_phase, one_mul]; exact ih

/-- States that follow a metric are nearly eigenvectors of every product of fields. -/
theorem eigen_list {x : ∀ ħ, HN (N ħ + 1)} {P P' : Coord 2 → ℝ} (hx : Follows T L f V N x P P' τ₀ τ₁) {τ : ℝ} (hτ : τ ∈ Icc τ₀ τ₁) (l : List (ℕ × Test L)) :
    Tendsto (fun ħ => ‖WL T L f V N ħ τ l (x ħ) - phases L f τ l P P' • x ħ‖) (𝓝[>] 0) (𝓝 0) := by
  induction l with
  | nil => simpa [WL, phases] using tendsto_const_nhds
  | cons a l ih =>
    have h1 := ih.add (eigen_limit hx hτ a.1 a.2)
    rw [add_zero] at h1
    refine squeeze_zero (fun _ => norm_nonneg _) (fun ħ => ?_) h1
    have e : WL T L f V N ħ τ (a :: l) (x ħ) - phases L f τ (a :: l) P P' • x ħ = WW T L f V N ħ τ a.1 a.2 (WL T L f V N ħ τ l (x ħ) - phases L f τ l P P' • x ħ) +
        phases L f τ l P P' • (WW T L f V N ħ τ a.1 a.2 (x ħ) - phase L f τ a.1 a.2 P P' • x ħ) := by
      have e1 : phases L f τ (a :: l) P P' = phases L f τ l P P' * phase L f τ a.1 a.2 P P' := by rw [phases, List.map_cons, List.prod_cons, mul_comm]; rfl
      rw [e1, map_sub, map_smul, smul_sub, smul_smul]
      show WW T L f V N ħ τ a.1 a.2 (WL T L f V N ħ τ l (x ħ)) - _ = _
      abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq (LinearIsometryEquiv.norm_map _ _)) ?_)
    rw [norm_smul, phases_norm, one_mul]

/-- **A superposition of universes is a mixture of them in all fields together.** -/
theorem superposition_joint [Nonempty ι] (hL : 0 < L) {x : ι → ∀ ħ, HN (N ħ + 1)} {P P' : ι → Coord 2 → ℝ} (hx : ∀ i, Follows T L f V N (x i) (P i) (P' i) τ₀ τ₁)
    (ha : ∀ i j, i ≠ j → SeenApart L f τ₀ τ₁ (P i) (P' i) (P j) (P' j)) {a : ι → ℂ} (h1 : ∑ i, ‖a i‖ ^ 2 = 1) : FollowsJoint T L f V N (unitSup a x) (fun i => ‖a i‖ ^ 2) P P' τ₀ τ₁ := by
  classical
  have hm := superposition (rate_sign hL) hx ha h1
  have hn := norm_sup hx ha h1
  have hu : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), unitSup a x ħ = ((‖sup a x ħ‖⁻¹ : ℝ) : ℂ) • sup a x ħ := (hn.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).mono fun ħ h => if_neg fun h0 => by rw [h0, norm_zero] at h; linarith
  refine ⟨hm.unit, hm.energy, fun τ hτ l => ?_⟩
  have hel : ∀ i j, Tendsto (fun ħ => ⟪x i ħ, WL T L f V N ħ τ l (x j ħ)⟫_ℂ) (𝓝[>] 0) (𝓝 (if i = j then phases L f τ l (P j) (P' j) else 0)) := fun i j => by
    have h2 : Tendsto (fun ħ => ⟪x i ħ, WL T L f V N ħ τ l (x j ħ)⟫_ℂ - phases L f τ l (P j) (P' j) * ⟪x i ħ, x j ħ⟫_ℂ) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (eigen_list (hx j) hτ l)
      filter_upwards [self_mem_nhdsWithin] with ħ hħ
      rw [← inner_smul_right, ← inner_sub_right]
      exact (norm_inner_le_norm _ _).trans (by rw [(hx i).unit ħ hħ, one_mul])
    have h3 := h2.add (((element hx ha i j).1).const_mul (phases L f τ l (P j) (P' j)))
    simp only [sub_add_cancel, zero_add] at h3
    convert h3 using 2
    split_ifs <;> simp
  have h2 := sum_limit a hel
  have e : ∀ ħ, ∑ i, ∑ j, conj (a i) * (a j * ⟪x i ħ, WL T L f V N ħ τ l (x j ħ)⟫_ℂ) = ⟪sup a x ħ, WL T L f V N ħ τ l (sup a x ħ)⟫_ℂ := fun ħ => by
    rw [sup, WL_sum, sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [inner_sum]; exact Finset.sum_congr rfl fun j _ => by rw [WL_smul, inner_smul_left, inner_smul_right]
  simp only [e] at h2
  have h3 := (((Complex.continuous_ofReal.tendsto _).comp ((hn.inv₀ one_ne_zero).pow 2))).mul h2
  simp only [inv_one, one_pow, Complex.ofReal_one, one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [hu] with ħ h4
  rw [h4, WL_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  simp only [Function.comp_apply]; push_cast; ring

/-- The value of a field on a metric does not see the copy of the table. -/
theorem pv_phase (τ : ℝ) (P P' : Coord 2 → ℝ) (g : W) (a : ℕ × Test L) : pv L (fun θ => g • gowdyPt P P' (Gowdy.pt τ θ)) a = phase L obsO τ a.1 a.2 P P' := by
  rw [pv, phase]; congr 3
  exact intervalIntegral.integral_congr fun θ _ => by show _ * _ = _ * _; rw [(obsO a.1).2 g]

/-- The fields together, at one time, as functions of the positions. -/
theorem good_of_joint (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {x : ∀ ħ, HN (N ħ + 1)} {w : ι → ℝ} {P P' : ι → Coord 2 → ℝ} (h : FollowsJoint T L obsO V N x w P P' τ₀ τ₁) (g : ι → W) {τ : ℝ} (hτ : τ ∈ Icc τ₀ τ₁) :
    Good L (fun ħ => V ħ (N ħ) τ 0 (x ħ)) w (fun i θ => g i • gowdyPt (P i) (P' i) (Gowdy.pt τ θ)) (fun _ _ => 1) fun _ => 1 := by
  refine ⟨fun _ => continuous_const, ⟨1, fun _ _ => by simp⟩, fun l => ?_⟩
  have h1 := h.fields τ hτ l
  have e1 : ∀ i, (1 : ℂ) * (l.map (pv L fun θ => g i • gowdyPt (P i) (P' i) (Gowdy.pt τ θ))).prod = phases L obsO τ l (P i) (P' i) := fun i => by
    rw [one_mul, phases]; congr 2; exact funext fun a => pv_phase τ _ _ _ a
  simp only [e1]
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ħ hħ
  have hflow := hV ħ hħ (N ħ)
  have back : ∀ y : HN (N ħ + 1), V ħ (N ħ) τ 0 (V ħ (N ħ) 0 τ y) = y := fun y => by
    have := congrArg (fun S : HN (N ħ + 1) ≃ₗᵢ[ℂ] HN (N ħ + 1) => S y) (hflow.comp τ 0 τ)
    rw [hflow.refl] at this; exact this
  have forth : V ħ (N ħ) 0 τ (V ħ (N ħ) τ 0 (x ħ)) = x ħ := by
    have := congrArg (fun S : HN (N ħ + 1) ≃ₗᵢ[ℂ] HN (N ħ + 1) => S (x ħ)) (hflow.comp 0 τ 0)
    rw [hflow.refl] at this; exact this
  obtain ⟨y, hy⟩ : ∃ y, y = V ħ (N ħ) τ 0 (x ħ) := ⟨_, rfl⟩
  have key : ∃ u : HN (N ħ + 1), WL T L obsO V N ħ τ l (x ħ) = V ħ (N ħ) 0 τ u ∧ (u : (Fin (N ħ + 1) → ℍ) → ℂ) =ᵐ[muN (N ħ + 1)] fun z => (l.map fun b => ev L (N ħ) b z).prod * y z := by
    clear h1 e1
    induction l with
    | nil => exact ⟨y, by rw [hy, forth]; rfl, ae_of_all _ fun z => by simp⟩
    | cons a l ih =>
      obtain ⟨u, u1, u2⟩ := ih
      refine ⟨phaseOp (smear L (fun _ => obsO) (N ħ) a.1 a.2) u, ?_, ?_⟩
      · show WW T L obsO V N ħ τ a.1 a.2 (WL T L obsO V N ħ τ l (x ħ)) = _
        rw [u1]
        show V ħ (N ħ) 0 τ (phaseOp (smear L (fun _ => obsO) (N ħ) a.1 a.2) (V ħ (N ħ) τ 0 (V ħ (N ħ) 0 τ u))) = _
        rw [back]
      · filter_upwards [phaseOp_ae (smear L (fun _ => obsO) (N ħ) a.1 a.2) u, u2] with z b1 b2
        rw [b1, b2, List.map_cons, List.prod_cons, ← mul_assoc]; rfl
  obtain ⟨u, u1, u2⟩ := key
  rw [u1]
  nth_rewrite 1 [← forth]
  rw [LinearIsometryEquiv.inner_map_map, ← hy, (Fac.inner_int (ae_eq_refl (y : (Fin (N ħ + 1) → ℍ) → ℂ)) u2).1, mean]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [one_mul]
  have : conj (y z) * y z = ((‖y z‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul']; push_cast; rfl
  rw [← this]; ring
end joint

/-! ## 2. A time on which the other paths are the same or apart -/

section times
variable {ι : Type*} {L : ℝ} {a b : ℝ} {u : ι → ℝ × ℝ → ℍ}

/-- The path `k` is apart from the path `i` on the times `(a, b)`. -/
def Ap (L a b r : ℝ) (u : ι → ℝ × ℝ → ℍ) (i k : ι) : Prop := ∃ g : ℝ → ℝ, Continuous g ∧ (∀ θ, 0 ≤ g θ ∧ g θ ≤ 1) ∧ 0 < ∫ θ in (0 : ℝ)..L, g θ ∧ ∀ t ∈ Ioo a b, ∀ s ∈ Ioo a b, ∀ θ, g θ ≠ 0 → 2 * r ≤ ‖(u k (t, θ) : ℂ) - u i (s, θ)‖

theorem Ap.mono {a' b' r r' : ℝ} {i k : ι} (h : Ap L a b r u i k) (ha : a ≤ a') (hb : b' ≤ b) (hr : r' ≤ r) : Ap L a' b' r' u i k := by
  obtain ⟨g, g1, g2, g3, g4⟩ := h
  exact ⟨g, g1, g2, g3, fun t ht s hs θ h0 => (by linarith : 2 * r' ≤ 2 * r).trans (g4 t ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩ s ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩ θ h0)⟩

/-- **In every interval of times there is a shorter one on which each of the other paths either is the path `i` or is apart from it.** -/
theorem exists_times (hL : 0 < L) (hab : a < b) (hc : ∀ k, ∀ t ∈ Ioo a b, ∀ θ, ContinuousAt (fun p => (u k p : ℂ)) (t, θ)) (hp : ∀ k, ∀ t ∈ Ioo a b, ∀ θ, u k (t, θ + L) = u k (t, θ)) (i : ι) (S : Finset ι) :
    ∃ a' b' r : ℝ, ∃ R : Finset ι, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ 0 < r ∧ r ≤ 1 ∧ (∀ k ∈ S, k ∉ R → ∀ t ∈ Ioo a' b', ∀ θ, u k (t, θ) = u i (t, θ)) ∧ ∀ k ∈ R, Ap L a' b' r u i k := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨a, b, 1, ∅, le_rfl, hab, le_rfl, one_pos, le_rfl, by simp, by simp⟩
  | insert k S hk ih =>
    obtain ⟨a', b', r, R, h1, h2, h3, h4, h5, h6, h7⟩ := ih
    by_cases hsame : ∀ t ∈ Ioo a' b', ∀ θ, u k (t, θ) = u i (t, θ)
    · refine ⟨a', b', r, R, h1, h2, h3, h4, h5, fun m hm hmR => ?_, h7⟩
      rcases Finset.mem_insert.1 hm with rfl | hm
      · exact hsame
      · exact h6 m hm hmR
    push Not at hsame
    obtain ⟨t, ht, θ', hne'⟩ := hsame
    have hsub : Ioo a' b' ⊆ Ioo a b := Ioo_subset_Ioo h1 h3
    obtain ⟨θ, hθ, hne⟩ : ∃ θ ∈ Ico (0 : ℝ) L, u k (t, θ) ≠ u i (t, θ) := by
      have hper : Function.Periodic (fun θ => (u k (t, θ), u i (t, θ))) L := fun θ => by simp only [hp _ t (hsub ht)]
      obtain ⟨θ, hθ, e⟩ := hper.exists_mem_Ico₀ hL θ'
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      exact ⟨θ, hθ, by rw [← e1, ← e2]; exact hne'⟩
    obtain ⟨d, hd⟩ : ∃ d, d = ‖(u k (t, θ) : ℂ) - u i (t, θ)‖ := ⟨_, rfl⟩
    have hd0 : 0 < d := hd ▸ norm_pos_iff.2 (sub_ne_zero.2 fun h => hne (UpperHalfPlane.ext h))
    obtain ⟨δ₁, hδ₁, H₁⟩ := Metric.continuousAt_iff.1 (hc k t (hsub ht) θ) (d / 8) (by positivity)
    obtain ⟨δ₂, hδ₂, H₂⟩ := Metric.continuousAt_iff.1 (hc i t (hsub ht) θ) (d / 8) (by positivity)
    obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ := ⟨min δ₁ δ₂, by positivity, min_le_left _ _, min_le_right _ _⟩
    refine ⟨max a' (t - δ), min b' (t + δ), min r (d / 4), insert k R, h1.trans (le_max_left _ _), ?_, (min_le_left _ _).trans h3, by positivity, (min_le_left _ _).trans h5, fun m hm hmR s hs φ => ?_, fun m hm => ?_⟩
    · exact (max_lt ht.1 (by linarith)).trans (lt_min ht.2 (by linarith))
    · have hmk : m ≠ k := fun h => hmR (by rw [h]; exact Finset.mem_insert_self _ _)
      exact h6 m (Finset.mem_of_mem_insert_of_ne hm hmk) (fun h => hmR (Finset.mem_insert_of_mem h)) s ⟨(le_max_left _ _).trans_lt hs.1, hs.2.trans_le (min_le_left _ _)⟩ φ
    · rcases Finset.mem_insert.1 hm with rfl | hm
      swap
      · exact (h7 m hm).mono (le_max_left _ _) (min_le_left _ _) (min_le_left _ _)
      refine ⟨fun φ => max 0 (1 - |φ - θ| / δ), by fun_prop, fun φ => ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩, ?_, fun s hs s' hs' φ hφ => ?_⟩
      · refine intervalIntegral.integral_pos hL (by fun_prop) (fun φ _ => le_max_left _ _) ⟨θ, ⟨hθ.1, hθ.2.le⟩, ?_⟩
        rw [sub_self, abs_zero, zero_div, sub_zero]; exact lt_max_of_lt_right one_pos
      · have hφ' : |φ - θ| < δ := by
          by_contra hh
          refine hφ (max_eq_left (sub_nonpos.2 ?_))
          rw [one_le_div hδ]; exact not_lt.1 hh
        have hdist : ∀ s ∈ Ioo (max a' (t - δ)) (min b' (t + δ)), dist (s, φ) (t, θ) < δ := fun s hs => by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt]
          exact ⟨⟨by linarith [(le_max_right a' (t - δ)).trans_lt hs.1], by linarith [hs.2.trans_le (min_le_right b' (t + δ))]⟩, hφ'⟩
        have c1 := H₁ ((hdist s hs).trans_le hδ1)
        have c2 := H₂ ((hdist s' hs').trans_le hδ2)
        rw [dist_eq_norm] at c1 c2
        have e : (u m (t, θ) : ℂ) - u i (t, θ) = (u m (s, φ) : ℂ) - u i (s', φ) - ((u m (s, φ) : ℂ) - u m (t, θ)) + ((u i (s', φ) : ℂ) - u i (t, θ)) := by ring
        have c3 := (norm_add_le ((u m (s, φ) : ℂ) - u i (s', φ) - ((u m (s, φ) : ℂ) - u m (t, θ))) ((u i (s', φ) : ℂ) - u i (t, θ))).trans (add_le_add_left (norm_sub_le _ _) _)
        rw [← e, ← hd] at c3
        have := min_le_right r (d / 4)
        linarith

/-- On a short time the path `i` moves little. -/
theorem exists_slow_time (hL : 0 < L) (hab : a < b) {v : ℝ × ℝ → ℂ} (hc : ∀ t ∈ Ioo a b, ∀ θ, ContinuousAt v (t, θ)) (hp : ∀ t ∈ Ioo a b, ∀ θ, v (t, θ + L) = v (t, θ)) {r : ℝ} (hr : 0 < r) :
    ∃ a' b' : ℝ, a < a' ∧ a' < b' ∧ b' < b ∧ ∀ t ∈ Ioo a' b', ∀ s ∈ Ioo a' b', ∀ θ, ‖v (t, θ) - v (s, θ)‖ ≤ r / 4 := by
  obtain ⟨m, hm⟩ : ∃ m, m = (a + b) / 2 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = (b - a) / 4 := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; linarith
  have hsub : Icc (m - l) (m + l) ⊆ Ioo a b := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hK : IsCompact (Icc (m - l) (m + l) ×ˢ Icc (0 : ℝ) L) := isCompact_Icc.prod isCompact_Icc
  have hcK : ContinuousOn v (Icc (m - l) (m + l) ×ˢ Icc (0 : ℝ) L) := fun q hq => (hc q.1 (hsub hq.1) q.2).continuousWithinAt
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hcK) (r / 4) (by positivity)
  obtain ⟨e, he0, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ l ∧ 2 * e ≤ δ := ⟨min l (δ / 2), by positivity, min_le_left _ _, by linarith [min_le_right l (δ / 2)]⟩
  refine ⟨m - e, m + e, by linarith, by linarith, by linarith, fun t ht s hs θ => ?_⟩
  have mem : ∀ t ∈ Ioo (m - e) (m + e), t ∈ Icc (m - l) (m + l) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hper : Function.Periodic (fun θ => (v (t, θ), v (s, θ))) L := fun θ => by simp only [hp t (hsub (mem t ht)), hp s (hsub (mem s hs))]
  obtain ⟨φ, hφ, e1⟩ := hper.exists_mem_Ico₀ hL θ
  have e2 := congrArg Prod.fst e1
  have e3 := congrArg Prod.snd e1
  simp only at e2 e3
  rw [e2, e3, ← dist_eq_norm]
  refine (H (t, φ) ⟨mem t ht, Ico_subset_Icc_self hφ⟩ (s, φ) ⟨mem s hs, Ico_subset_Icc_self hφ⟩ ?_).le
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_lt]
  exact ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
end times

/-! ## 3. Every metric of a mixture is a solution -/

/-- **Every metric of positive weight in a mixture that is followed solves Einstein's field equations.** -/
theorem only_mix {κ : Type*} (T : WaveSystem κ) {L : ℝ} (hL : 0 < L) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n))
    {ι : Type*} [Fintype ι] {P P' : ι → Coord 2 → ℝ} {τ₀ τ₁ : ℝ} {x : ∀ ħ, HN (ptsN ħ + 1)} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hP : ∀ i, ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 (P i) r) (hP' : ∀ i, ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 (P' i) r)
    (pP : ∀ i t x, P i (Gowdy.pt t (x + L)) = P i (Gowdy.pt t x)) (pP' : ∀ i t x, P' i (Gowdy.pt t (x + L)) = P' i (Gowdy.pt t x)) (hin : ∀ i, InTable (P i) (P' i) τ₀ τ₁)
    (hx : FollowsJoint T L obsO V ptsN x w P P' τ₀ τ₁) {i : ι} (hi : 0 < w i) : FieldEquations (P i) (P' i) {r | r 0 ∈ Ioo τ₀ τ₁} := by
  classical
  choose g hg using hin
  obtain ⟨u, hu⟩ : ∃ u : ι → ℝ × ℝ → ℍ, u = fun k r => g k • gowdyPt (P k) (P' k) (Gowdy.pt r.1 r.2) := ⟨_, rfl⟩
  have path : ∀ k {σ τ : ℝ}, τ₀ < σ → τ < τ₁ → Path L σ τ fun r => (u k r : ℂ) := fun k σ τ h0 h1 => by rw [hu]; exact path_of_metric h0 h1 (hP k) (hP' k) (pP k) (pP' k) (hg k)
  have cu : ∀ k, ∀ t ∈ Ioo τ₀ τ₁, ∀ θ, ContinuousAt (fun p => (u k p : ℂ)) (t, θ) := fun k t ht θ => by
    obtain ⟨s, hs1, hs2⟩ := exists_between ht.1
    obtain ⟨s', hs1', hs2'⟩ := exists_between ht.2
    exact ((path k hs1 hs2').smooth (t, θ) ⟨hs2.le, hs1'.le⟩).continuousAt
  have pu : ∀ k t θ, u k (t, θ + L) = u k (t, θ) := fun k t θ => by rw [hu]; simp only [gowdyPt, pP, pP']
  -- the law on a part of every interval of times
  have dense : ∀ a b : ℝ, τ₀ ≤ a → a < b → b ≤ τ₁ → ∃ t ∈ Ioo a b, ∀ r : Coord 2, r 0 = t → waveP (P i) (P' i) r = 0 ∧ waveQ (P i) (P' i) r = 0 := fun a b h0 hab h1 => by
    have sub1 : Ioo a b ⊆ Ioo τ₀ τ₁ := Ioo_subset_Ioo h0 h1
    obtain ⟨a₁, b₁, r, R, q1, q2, q3, hr, hr1, hsame, hap⟩ := exists_times (u := u) hL hab (fun k t ht => cu k t (sub1 ht)) (fun k t _ => pu k t) i Finset.univ
    have sub2 : Ioo a₁ b₁ ⊆ Ioo τ₀ τ₁ := (Ioo_subset_Ioo q1 q3).trans sub1
    obtain ⟨a₂, b₂, s1, s2, s3, hslow⟩ := exists_slow_time hL q2 (v := fun p => (u i p : ℂ)) (fun t ht => cu i t (sub2 ht)) (fun t _ θ => by rw [pu]) hr
    have hlo : τ₀ < a₂ := h0.trans_lt (q1.trans_lt s1)
    have hhi : b₂ < τ₁ := (s3.trans_le q3).trans_le h1
    have hF := fieldEquations_of_weakLaw (P := P i) (P' := P' i) (τ₀ := a₂) (τ₁ := b₂) hL (fun r hr => hP i r ⟨hlo.trans hr.1, hr.2.trans hhi⟩) (fun r hr => hP' i r ⟨hlo.trans hr.1, hr.2.trans hhi⟩) (pP i) (pP' i) (g := g i)
      (fun t ht => hg i t ⟨hlo.le.trans ht.1, ht.2.trans hhi.le⟩) fun σ τ h2 h3 h4 => by
        have mem : ∀ t ∈ Icc σ τ, t ∈ Ioo a₂ b₂ := fun t ht => ⟨h2.trans_le ht.1, ht.2.trans_lt h4⟩
        have mem1 : ∀ t ∈ Icc σ τ, t ∈ Ioo a₁ b₁ := fun t ht => ⟨s1.trans (mem t ht).1, (mem t ht).2.trans s3⟩
        have mem0 : ∀ t ∈ Icc σ τ, t ∈ Icc τ₀ τ₁ := fun t ht => Ioo_subset_Icc_self (sub2 (mem1 t ht))
        have hσ : σ ∈ Icc σ τ := left_mem_Icc.2 h3.le
        have hA : Apart L σ τ r u i R := by
          refine ⟨fun t ht θ => hslow t (mem t ht) σ (mem σ hσ) θ, fun k hk t ht θ => hsame k (Finset.mem_univ k) hk t (mem1 t ht) θ, fun k hk => ?_, fun k hk => ?_⟩
          · obtain ⟨g', g1, g2, g3, g4⟩ := hap k hk
            exact ⟨g', g1, g2, g3, fun t ht θ => g4 t (mem1 t ht) σ (mem1 σ hσ) θ⟩
          · obtain ⟨g', g1, g2, g3, g4⟩ := hap k hk
            obtain ⟨θ, hθ⟩ : ∃ θ, g' θ ≠ 0 := by
              by_contra hc; push Not at hc
              rw [show g' = fun _ => 0 from funext hc] at g3; simp at g3
            have hne : u i (σ, θ) ≠ u k (σ, θ) := fun h => by
              have := g4 σ (mem1 σ hσ) σ (mem1 σ hσ) θ hθ
              rw [h, sub_self, norm_zero] at this; linarith
            have cm : ∀ m, Continuous fun θ => gowdyPt (P m) (P' m) (Gowdy.pt σ θ) := fun m => by
              have c1 : Continuous fun θ => u m (σ, θ) := by
                rw [UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuous_iff]
                exact continuous_iff_continuousAt.2 fun θ => (cu m σ (sub2 (mem1 σ hσ)) θ).comp (f := fun θ : ℝ => (σ, θ)) (by fun_prop)
              have e : (fun θ => gowdyPt (P m) (P' m) (Gowdy.pt σ θ)) = fun θ => (g m)⁻¹ • u m (σ, θ) := funext fun θ => by rw [hu]; simp only [inv_smul_smul]
              rw [e]
              refine UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuous_iff.2 (continuous_iff_continuousAt.2 fun θ => ?_)
              have hsm := contDiffAt_smul (g m)⁻¹ (w := fun r : ℝ × ℝ => u m r) (r := (σ, θ)) (n := 2) ((path m (hlo.trans h2) (h4.trans hhi)).smooth (σ, θ) hσ)
              exact hsm.continuousAt.comp (f := fun θ : ℝ => (σ, θ)) (by fun_prop)
            have pm : ∀ m θ, gowdyPt (P m) (P' m) (Gowdy.pt σ (θ + L)) = gowdyPt (P m) (P' m) (Gowdy.pt σ θ) := fun m θ => by simp only [gowdyPt, pP, pP']
            rw [hu] at hne
            obtain ⟨τ', hτ', v, h, hph⟩ := apart_of_ne hL obsO_separating (τ₀ := σ) (τ₁ := σ) (τ := σ) (θ₀ := θ) ⟨le_rfl, le_rfl⟩ (cm i) (cm k) (pm i) (pm k) (hg i σ (mem0 σ hσ) θ) (hg k σ (mem0 σ hσ) θ) hne
            obtain rfl : τ' = σ := le_antisymm hτ'.2 hτ'.1
            refine ⟨(v, h), ?_⟩
            rw [hu]; simp only [pv_phase]; exact hph
        obtain ⟨E, hE⟩ := hx.energy
        have := piece_law T hL h3 hV hx.unit (hE.mono fun ħ h t ht => h t (mem0 t ht)) (fun k => path k (hlo.trans h2) (h4.trans hhi)) hw (fun t ht => by
          rw [hu]; exact good_of_joint hV hx g (mem0 t ht)) hi hr hr1 hA
        rw [hu] at this
        exact this
    obtain ⟨t, t1, t2⟩ := exists_between s2
    exact ⟨t, ⟨(q1.trans_lt s1).trans t1, (t2.trans s3).trans_le q3⟩, fun r hr => hF r (by show r 0 ∈ Ioo a₂ b₂; rw [hr]; exact ⟨t1, t2⟩)⟩
  -- and by continuity at every time
  intro r hr
  have hr : r 0 ∈ Ioo τ₀ τ₁ := hr
  have d1 := fun j => contDiffAt_coordPartial (hP i r hr) (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num) j
  have d1' := fun j => contDiffAt_coordPartial (hP' i r hr) (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num) j
  have d2 := fun j k => (contDiffAt_coordPartial (d1 j) (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num) k).continuousAt
  have d2' := fun j k => (contDiffAt_coordPartial (d1' j) (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num) k).continuousAt
  have c1 := fun j => (d1 j).continuousAt
  have c1' := fun j => (d1' j).continuousAt
  have cP := (hP i r hr).continuousAt
  have cE : ContinuousAt (fun r : Coord 2 => Real.exp (-2 * r 0)) r := (Real.continuous_exp.comp (continuous_const.mul (continuous_apply (0 : Fin 2)))).continuousAt
  have cwP : ContinuousAt (waveP (P i) (P' i)) r := by
    unfold waveP
    exact ((d2 0 0).sub (cE.mul (d2 1 1))).sub (((cP.const_mul 2).rexp).mul (((c1' 0).pow 2).sub (cE.mul ((c1' 1).pow 2))))
  have cwQ : ContinuousAt (waveQ (P i) (P' i)) r := by
    unfold waveQ
    exact ((d2' 0 0).sub (cE.mul (d2' 1 1))).add ((((c1 0).mul (c1' 0)).sub (cE.mul ((c1 1).mul (c1' 1)))).const_mul 2)
  have line : Tendsto (fun t : ℝ => Gowdy.pt t (r 1)) (𝓝 (r 0)) (𝓝 r) := by
    have h : Continuous fun t : ℝ => Gowdy.pt t (r 1) := continuous_pi fun m => by fin_cases m <;> simp [Gowdy.pt] <;> fun_prop
    have := h.tendsto (r 0); rwa [Gowdy.pt_eta] at this
  have zero : ∀ {F : Coord 2 → ℝ}, ContinuousAt F r → (∀ a b : ℝ, τ₀ ≤ a → a < b → b ≤ τ₁ → ∃ t ∈ Ioo a b, F (Gowdy.pt t (r 1)) = 0) → F r = 0 := fun {F} hF H => by
    by_contra hne
    have h1 := (hF.tendsto.comp line).eventually_ne hne
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨t, ht, h3⟩ := H (max τ₀ (r 0 - δ)) (min τ₁ (r 0 + δ)) (le_max_left _ _) ((max_lt hr.1 (by linarith)).trans (lt_min hr.2 (by linarith))) (min_le_left _ _)
    refine h2 (y := t) ?_ h3
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right τ₀ (r 0 - δ)).trans_lt ht.1], by linarith [ht.2.trans_le (min_le_right τ₁ (r 0 + δ))]⟩
  exact ⟨zero cwP fun a b h0 h1 h2 => by obtain ⟨t, ht, h⟩ := dense a b h0 h1 h2; exact ⟨t, ht, (h _ rfl).1⟩, zero cwQ fun a b h0 h1 h2 => by obtain ⟨t, ht, h⟩ := dense a b h0 h1 h2; exact ⟨t, ht, (h _ rfl).2⟩⟩

/-! ## 4. Both directions -/

/-- **The finite mixtures that the quantum circle follows are those of solutions.** For every wave system and every length of the circle, on the lattices of `rootIIJoint`:
(1) every finite probability on Gowdy metrics that solve Einstein's equations with streams of light and lie in the table, every two of them somewhere at different points of the table, is followed by pure states of bounded energy, in all fields together;
(2) if states of bounded energy follow a finite mixture of periodic metrics of class `C²` in the table, in all fields together, then every one of them of positive weight solves Einstein's equations with streams of light. No hypothesis. -/
theorem rootII_mixtures (T : WaveSystem ℕ) {L : ℝ} (hL : 0 < L) : ∃ (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (N : ℝ → ℕ),
    Separating f ∧ (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) ∧ (∃ α : ℝ, 0 < α ∧ ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ħ ^ (-α) ≤ N ħ) ∧
    (∀ (ι : Type) [Fintype ι] (P P' : ι → Coord 2 → ℝ) (T0 τ₀ τ₁ : ℝ), T0 < τ₀ →
      (∀ i, (∀ r ∈ late T0, ContDiffAt ℝ 3 (P i) r) ∧ (∀ r ∈ late T0, ContDiffAt ℝ 3 (P' i) r) ∧ (∀ t x, T0 < t → P i (Gowdy.pt t (x + L)) = P i (Gowdy.pt t x)) ∧ (∀ t x, T0 < t → P' i (Gowdy.pt t (x + L)) = P' i (Gowdy.pt t x)) ∧
        SolvesWithLight L (P i) (P' i) (late T0) ∧ InTable (P i) (P' i) τ₀ τ₁) →
      (∀ i j, i ≠ j → SeenApart L f τ₀ τ₁ (P i) (P' i) (P j) (P' j)) → ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → ∃ x, FollowsJoint T L f V N x w P P' τ₀ τ₁) ∧
    ∀ (ι : Type) [Fintype ι] (P P' : ι → Coord 2 → ℝ) (τ₀ τ₁ : ℝ) (w : ι → ℝ) (x : ∀ ħ, HN (N ħ + 1)), (∀ i, 0 ≤ w i) →
      (∀ i, (∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 (P i) r) ∧ (∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 (P' i) r) ∧ (∀ t x, P i (Gowdy.pt t (x + L)) = P i (Gowdy.pt t x)) ∧ (∀ t x, P' i (Gowdy.pt t (x + L)) = P' i (Gowdy.pt t x)) ∧ InTable (P i) (P' i) τ₀ τ₁) →
      FollowsJoint T L f V N x w P P' τ₀ τ₁ → ∀ i, 0 < w i → SolvesWithLight L (P i) (P' i) {r | r 0 ∈ Ioo τ₀ τ₁} := by
  obtain ⟨-, V, -, hV⟩ := exists_obs_flows T hL
  refine ⟨obsO, V, ptsN, obsO_separating, hV, ⟨1 / 49, by norm_num, .of_forall ptsN_ge⟩, fun ι _ P P' T0 τ₀ τ₁ h0 hm hd w hw h1 => ?_, fun ι _ P P' τ₀ τ₁ w x hw hm hx i hi => ?_⟩
  · have hne : Nonempty ι := by
      by_contra hc
      rw [not_nonempty_iff] at hc
      rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
      exact zero_ne_one h1
    choose x hx using fun i => everyLight T hL obsO V hV (P i) (P' i) T0 τ₀ τ₁ (hm i).1 (hm i).2.1 (hm i).2.2.1 (hm i).2.2.2.1 (hm i).2.2.2.2.1 h0 (hm i).2.2.2.2.2
    have hsq : ∀ i, ‖((√(w i) : ℝ) : ℂ)‖ ^ 2 = w i := fun i => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hw i)]
    have h2 := superposition_joint (a := fun i => ((√(w i) : ℝ) : ℂ)) hL hx hd (by simp only [hsq]; exact h1)
    simp only [hsq] at h2
    exact ⟨_, h2⟩
  · have hF := only_mix T hL V hV hw (fun i => (hm i).1) (fun i => (hm i).2.1) (fun i => (hm i).2.2.1) (fun i => (hm i).2.2.2.1) (fun i => (hm i).2.2.2.2) hx hi
    rcases (Ioo τ₀ τ₁).eq_empty_or_nonempty with h | ⟨t₁, ht₁⟩
    · have no : ∀ r : Coord 2, r 0 ∉ Ioo τ₀ τ₁ := fun r => by rw [h]; exact Set.notMem_empty _
      exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun r hr => absurd hr (no r), fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun p hp => absurd hp (no (Gowdy.base p))⟩
    · obtain ⟨lam, c, d, hc, hd, -, -, a1, a2, a3⟩ := light_of_field hL (hm i).1 (hm i).2.1 (hm i).2.2.1 (hm i).2.2.2.1 hF ht₁
      exact ⟨lam, fun _ => c, fun _ => d, fun r hr => ⟨a1 r hr, contDiffAt_const, contDiffAt_const, hc, hd⟩, fun t x ht => ⟨a2 t x ht, rfl, rfl⟩, a3⟩

end RH.GravityLaw.MixConverse

#print axioms RH.GravityLaw.MixConverse.superposition_joint
#print axioms RH.GravityLaw.MixConverse.only_mix
#print axioms RH.GravityLaw.MixConverse.rootII_mixtures
