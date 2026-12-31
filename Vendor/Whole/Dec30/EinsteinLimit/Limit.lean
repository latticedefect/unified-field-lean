import Vendor.Whole.Dec30.EinsteinLimit.Classical
import Vendor.Whole.Dec30.EinsteinLimit.Phase
import Vendor.Whole.Dec30.EinsteinLimit.Wave
import Vendor.Whole.Dec30.EinsteinLimit.Diagonal
import Vendor.Whole.Dec24.GravityLaw.Root.Theory

/-!
# Every Gowdy solution of Einstein's vacuum equations in the table is a classical limit of the quantum lattices

`latGowdy T L ħ n f V`: the lattice of `n + 1` tables with Planck's constant `ħ` and no renormalisation (`gRen` with `Z = 1`, insertions `f v`), as a `Root.GowdyField`: the spaces are the state spaces of the lattice, the evolution
is a solution `V` of its Schrödinger equation (`IsLatticeFlow`), the fields are the exponentials of the smeared observables.

* `Fol L n ħ a b Z η`: at the times `[a, b]` some unit state of the lattice is within `η` of the wave map `Z`, up to a part of norm `η`.
* `fol_of_wave`: for every Gowdy wave map that stays in the open table on `[a, b]`, and every `η`, this holds for all large `n` and then all small `ħ`.
* **`einstein_limit`**: for each length `L` there is one choice `N ħ → ∞` of the number of points, the same for every wave system, all observables and all solutions, for which the fields `latGowdy T L ħ (N ħ) f` satisfy
  `Root.ClassicalLimit`: every Gowdy metric that solves Einstein's vacuum equations, while its points stay in one open copy of the table, is followed by unit states of the lattice as `ħ → 0`. The hypotheses are `L > 0`
  and that `V` solves the Schrödinger equation (such `V` exist). The state depends on the solution and on the interval of times.
  The number of points grows as `ħ → 0`; no rate is given, and the one in the proof is extremely slow. At a fixed `ħ` nothing is said about `n → ∞`: that is the order of limits of `RootIIRen`, which stays open.
* `einstein_limit_exists`: with the evolutions that exist (`exists_gowdyFlow`) and observables that separate the points of the table.
* `wave_followed`: the metric of `Root.wavy_vacuum_in_table` is followed; that it is a vacuum metric, in the table and not constant along the circle, is that theorem.

One direction only: solutions are followed. The lattice follows the wave map equations for `P`, `P'`, and also wave maps that break Einstein's momentum constraint and so belong to no vacuum metric on the circle
(`Flux.lean`, `follows_nonzero_flux`); nothing here says that a path followed by states is a solution.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.Root

open RH.GravityLaw.Gowdy (late)

open scoped Topology InnerProductSpace

universe u

/-! ## 1. The lattice as a field -/

/-- **The lattice of `n + 1` tables with Planck's constant `ħ`, as a `GowdyField`.** The rotations of the circle, which `ClassicalLimit` does not use, are put equal to the identity. -/
def latGowdy {κ : Type u} (T : WaveSystem κ) (L ħ : ℝ) (n : ℕ) (f : ℕ → Obs) (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) : GowdyField L where
  H _ := HN (n + 1)
  vacuum := vac T (n + 1) (eps_nonneg (gRen (fun _ _ => 1) ħ) n 0)
  φ _ v h := phaseU (smear L (fun _ => f) n v h)
  U := V
  R _ := LinearIsometryEquiv.refl ℂ (HN (n + 1))

/-- Its products of insertions are those of the lattice theory. -/
theorem latGowdy_state {κ : Type u} (T : WaveSystem κ) (L ħ : ℝ) (n : ℕ) (f : ℕ → Obs) (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (w : List (Insertion L)) :
    (latGowdy T L ħ n f V).state w = latState T L (gRen (fun _ _ => 1) ħ) n (fun _ _ => f) V w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (fun x => V 0 a.1 (phaseOp (smear L (fun _ => f) n a.2.1 a.2.2) (V a.1 0 x))) ih

/-! ## 2. One solution -/

/-- The open table in the coordinate. -/
def tileC : Set ℂ := {w | 0 < w.re ∧ w.re < 1 / 2 ∧ 1 < Complex.normSq w ∧ 0 < w.im}

theorem isOpen_tileC : IsOpen tileC :=
  (isOpen_lt continuous_const Complex.continuous_re).inter ((isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_normSq).inter (isOpen_lt continuous_const Complex.continuous_im)))

theorem coe_mem_tileC {z : ℍ} : (z : ℂ) ∈ tileC ↔ z ∈ tile := ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, z.im_pos⟩⟩

/-- The points of the lattice on a map. -/
def smp (L : ℝ) (n : ℕ) (Z : ℝ × ℝ → ℂ) (t : ℝ) : Fin (n + 1) → ℂ := fun j => Z (t, j * (L / (n + 1)))

/-- **Some state of the lattice follows `Z` on the times `[a, b]`, to the accuracy `η`**, for every wave system and every evolution. -/
def Fol (L : ℝ) (n : ℕ) (ħ a b : ℝ) (Z : ℝ × ℝ → ℂ) (η : ℝ) : Prop :=
  ∀ {κ : Type u} (T : WaveSystem κ) (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)), IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V →
    ∃ x : HN (n + 1), ‖x‖ = 1 ∧ ∀ t ∈ Icc a b, ‖indV (measurableSet_far η (smp L n Z t)) (V t 0 x)‖ ≤ η

/-- A state that follows `Z` follows every map near `Z`. -/
theorem Fol.near {L : ℝ} {n : ℕ} {ħ a b : ℝ} {Z Z' : ℝ × ℝ → ℂ} {η η' : ℝ} (h : Fol.{u} L n ħ a b Z η) (hd : ∀ t ∈ Icc a b, ∀ j : Fin (n + 1), ‖smp L n Z t j - smp L n Z' t j‖ ≤ η' - η)
    (hη : η ≤ η') : Fol.{u} L n ħ a b Z' η' := fun T V hV => by
  obtain ⟨x, h1, h2⟩ := h T V hV
  refine ⟨x, h1, fun t ht => (norm_indV_mono _ (measurableSet_far η (smp L n Z t)) ?_ _).trans ((h2 t ht).trans hη)⟩
  rintro w ⟨j, hj⟩
  refine ⟨j, ?_⟩
  have h3 : ‖(w j : ℂ) - smp L n Z' t j‖ ≤ ‖(w j : ℂ) - smp L n Z t j‖ + ‖smp L n Z t j - smp L n Z' t j‖ := by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _); congr 1; ring
  linarith [hd t ht j]

/-- By the period, a property of `Z` on `[a, b] × [0, L]` holds on `[a, b] × ℝ`. -/
theorem per_all {L T0 : ℝ} (hL : 0 < L) {Z : ℝ × ℝ → ℂ} (hZ : IsWave L T0 Z) {t : ℝ} (ht : T0 < t) (θ : ℝ) : ∃ θ' ∈ Icc (0 : ℝ) L, Z (t, θ) = Z (t, θ') := by
  have hp : Function.Periodic (fun x => Z (t, x)) L := fun x => hZ.per t x ht
  obtain ⟨y, hy, e⟩ := hp.exists_mem_Ico₀ hL θ
  exact ⟨y, ⟨hy.1, hy.2.le⟩, e⟩

theorem continuousOn_wave {L T0 : ℝ} {Z : ℝ × ℝ → ℂ} (hZ : IsWave L T0 Z) : ContinuousOn Z {r | T0 < r.1} := fun r hr => (hZ.smooth r hr).continuousAt.continuousWithinAt

/-- A wave map that stays in the open table on `[a, b]` does so on a larger interval. -/
theorem exists_longer {L T0 a b : ℝ} (hL : 0 < L) {Z : ℝ × ℝ → ℂ} (hZ : IsWave L T0 Z) (ha : T0 < a) (hin : ∀ t ∈ Icc a b, ∀ θ, Z (t, θ) ∈ tileC) :
    ∃ δ : ℝ, 0 < δ ∧ T0 < a - δ ∧ ∀ t ∈ Icc (a - δ) (b + δ), ∀ θ, Z (t, θ) ∈ tileC := by
  set K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc 0 L with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hU : IsOpen ({r : ℝ × ℝ | T0 < r.1} ∩ Z ⁻¹' tileC) := (continuousOn_wave hZ).isOpen_inter_preimage (isOpen_after T0) isOpen_tileC
  obtain ⟨δ, hδ, h⟩ := hKc.exists_cthickening_subset_open hU fun r hr => ⟨ha.trans_le hr.1.1, hin r.1 hr.1 r.2⟩
  have near : ∀ t ∈ Icc (a - min δ ((a - T0) / 2)) (b + min δ ((a - T0) / 2)), a ≤ b → ∃ s ∈ Icc a b, dist t s ≤ δ := fun t ht hab => by
    have hm := min_le_left δ ((a - T0) / 2)
    refine ⟨max a (min t b), ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩, ?_⟩
    rw [Real.dist_eq, abs_le]
    constructor
    · rcases le_total t b with h1 | h1
      · rw [min_eq_left h1]; rcases le_total a t with h2 | h2
        · rw [max_eq_right h2]; linarith
        · rw [max_eq_left h2]; linarith [ht.1]
      · rw [min_eq_right h1, max_eq_right hab]; linarith
    · rcases le_total t b with h1 | h1
      · rw [min_eq_left h1]; linarith [le_max_right a t]
      · rw [min_eq_right h1, max_eq_right hab]; linarith [ht.2]
  by_cases hab : a ≤ b
  · refine ⟨min δ ((a - T0) / 2), by have : 0 < a - T0 := by linarith
                                     positivity, by linarith [min_le_right δ ((a - T0) / 2)], fun t ht θ => ?_⟩
    have ht0 : T0 < t := by linarith [min_le_right δ ((a - T0) / 2), ht.1]
    obtain ⟨θ', hθ', e⟩ := per_all hL hZ ht0 θ
    obtain ⟨s, hs, hd⟩ := near t ht hab
    rw [e]
    refine (h (Metric.mem_cthickening_of_dist_le (t, θ') (s, θ') δ K ⟨hs, hθ'⟩ ?_)).2
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hd
  · rw [not_le] at hab
    refine ⟨min ((a - T0) / 2) ((a - b) / 3), by have : 0 < a - T0 := by linarith
                                                 have : 0 < a - b := by linarith
                                                 positivity, by linarith [min_le_left ((a - T0) / 2) ((a - b) / 3)], fun t ht => ?_⟩
    exfalso
    linarith [ht.1, ht.2, min_le_right ((a - T0) / 2) ((a - b) / 3)]

/-- **Every wave map that stays in the open table is followed by the quantum lattice**, for all large numbers of points and then all small `ħ`. -/
theorem fol_of_wave {L T0 a b : ℝ} (hL : 0 < L) {Z : ℝ × ℝ → ℂ} (hZ : IsWave L T0 Z) (ha : T0 < a) (hab : a ≤ b) (hin : ∀ t ∈ Icc a b, ∀ θ, Z (t, θ) ∈ tileC) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), Fol.{u} L n ħ a b Z η := by
  obtain ⟨δ, hδ, hδ0, hδin⟩ := exists_longer hL hZ ha hin
  -- the distance to the walls on the longer interval
  set K : Set (ℝ × ℝ) := Icc (a - δ) (b + δ) ×ˢ Icc 0 L with hK
  have hKc : IsCompact (Z '' K) := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ((continuousOn_wave hZ).mono fun r hr => hδ0.trans_le hr.1.1)
  obtain ⟨ρ, hρ, h1⟩ := hKc.exists_cthickening_subset_open isOpen_tileC (by rintro _ ⟨r, hr, rfl⟩; exact hδin r.1 hr.1 r.2)
  obtain ⟨n₀, hn₀⟩ := exists_lattice_near hL hδ0 (show a - δ < b + δ by linarith) hZ (show 0 < min ρ (η / 2) by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨z, p, q, hw, hnear⟩ := hn₀ n hn
  have hz : ∀ t ∈ Icc (a - δ) (b + δ), ∀ j, z t j ∈ tile := fun t ht j => by
    obtain ⟨θ', hθ', e⟩ := per_all hL hZ (hδ0.trans_le ht.1) (j * (L / (n + 1)))
    refine coe_mem_tileC.1 (h1 (Metric.mem_cthickening_of_dist_le _ (Z (t, θ')) ρ _ ⟨(t, θ'), ⟨ht, hθ'⟩, rfl⟩ ?_))
    rw [dist_eq_norm, ← e]
    exact (hnear t ht j).le.trans (min_le_left _ _)
  obtain ⟨u, hu, hq⟩ := exists_rayPath hL hw hz (t₀ := a) (t₁ := b) (by linarith) hab (by linarith)
  filter_upwards [follow_rayPath hL hu (show 0 < η / 2 by positivity)] with ħ hħ κ T V hV
  obtain ⟨x, hx1, hx2⟩ := hħ T V hV
  refine ⟨x, hx1, fun t ht => (norm_indV_mono _ (measurableSet_far (η / 2) (u t).2.2.2.2) ?_ _).trans ((hx2 t ht).trans (by linarith))⟩
  rintro w ⟨j, hj⟩
  refine ⟨j, ?_⟩
  rw [hq t ht]
  have h3 := (hnear t ⟨by linarith [ht.1], by linarith [ht.2]⟩ j).le.trans (min_le_right _ _)
  have h4 : ‖(w j : ℂ) - smp L n Z t j‖ ≤ ‖(w j : ℂ) - cz (z t) j‖ + ‖(z t j : ℂ) - Z (t, j * (L / (n + 1)))‖ := by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _); congr 1; simp only [smp, cz]; ring
  linarith

/-! ## 3. One choice of the number of points for all solutions -/

/-- The part of space-time on which two solutions are compared. -/
abbrev Win (L a b : ℝ) : Type := ↥(Icc a b ×ˢ Icc (0 : ℝ) L)

instance (L a b : ℝ) : CompactSpace (Win L a b) := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)

/-- The wave maps that stay in the open table on `[a, b]`, as continuous functions on `[a, b] × [0, L]`. -/
def Sols (L a b : ℝ) : Set C(Win L a b, ℂ) :=
  {F | ∃ (Z : ℝ × ℝ → ℂ) (T0 : ℝ), IsWave L T0 Z ∧ T0 < a ∧ a ≤ b ∧ (∀ t ∈ Icc a b, ∀ θ, Z (t, θ) ∈ tileC) ∧ ∀ r : Win L a b, F r = Z r}

theorem Fol.mono {L : ℝ} {n : ℕ} {ħ a b a' b' : ℝ} {Z : ℝ × ℝ → ℂ} {η : ℝ} (h : Fol.{u} L n ħ a b Z η) (ha : a ≤ a') (hb : b' ≤ b) : Fol.{u} L n ħ a' b' Z η := fun T V hV => by
  obtain ⟨x, h1, h2⟩ := h T V hV
  exact ⟨x, h1, fun t ht => h2 t ⟨ha.trans ht.1, ht.2.trans hb⟩⟩

theorem site_mem {L : ℝ} (hL : 0 < L) {n : ℕ} (j : Fin (n + 1)) : (j : ℝ) * (L / (n + 1)) ∈ Icc (0 : ℝ) L := by
  refine ⟨by positivity, ?_⟩
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  have : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 j.2
  nlinarith

/-- **One choice of the number of points serves every wave map that stays in the table, at every accuracy.** -/
theorem exists_choice {L : ℝ} (hL : 0 < L) : ∃ N : ℝ → ℕ, Tendsto N (𝓝[>] 0) atTop ∧ ∀ {Z : ℝ × ℝ → ℂ} {T0 a b : ℝ}, IsWave L T0 Z → T0 < a → a ≤ b →
    (∀ t ∈ Icc a b, ∀ θ, Z (t, θ) ∈ tileC) → ∀ η : ℝ, 0 < η → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), Fol.{u} L (N ħ) ħ a b Z η := by
  have hsep : ∀ ab : ℚ × ℚ, ∃ c ⊆ Sols L ab.1 ab.2, c.Countable ∧ Sols L ab.1 ab.2 ⊆ closure c := fun ab =>
    (TopologicalSpace.IsSeparable.of_separableSpace (Sols L ab.1 ab.2)).exists_countable_dense_subset
  choose c hc hcc hcd using hsep
  have : ∀ ab, Countable (c ab) := fun ab => (hcc ab).to_subtype
  choose Zf Tf z1 z2 z3 z4 z5 using fun (ab : ℚ × ℚ) (F : c ab) => hc ab F.2
  obtain ⟨N, hN, hNP⟩ := diagonal (ι := (Σ ab : ℚ × ℚ, c ab) × ℕ) (P := fun i n ħ => Fol.{u} L n ħ i.1.1.1 i.1.1.2 (Zf i.1.1 i.1.2) (1 / ((i.2 : ℝ) + 1)))
    fun i => fol_of_wave hL (z1 i.1.1 i.1.2) (z2 i.1.1 i.1.2) (z3 i.1.1 i.1.2) (z4 i.1.1 i.1.2) (by positivity)
  refine ⟨N, hN, fun {Z T0 a b} hZ ha hab hin η hη => ?_⟩
  obtain ⟨δ, hδ, hδ0, hδin⟩ := exists_longer hL hZ ha hin
  obtain ⟨a', ha1, ha2⟩ := exists_rat_btwn (show a - δ < a by linarith)
  obtain ⟨b', hb1, hb2⟩ := exists_rat_btwn (show b < b + δ by linarith)
  have hin' : ∀ t ∈ Icc (a' : ℝ) b', ∀ θ, Z (t, θ) ∈ tileC := fun t ht => hδin t ⟨ha1.le.trans ht.1, ht.2.trans hb2.le⟩
  have hT : T0 < (a' : ℝ) := hδ0.trans ha1
  let F : C(Win L a' b', ℂ) := ⟨fun r => Z r, ((continuousOn_wave hZ).mono fun r hr => hT.trans_le hr.1.1).restrict⟩
  have hF : F ∈ Sols L ((a', b') : ℚ × ℚ).1 ((a', b') : ℚ × ℚ).2 := ⟨Z, T0, hZ, hT, (ha2.trans_le hab).le.trans hb1.le, hin', fun _ => rfl⟩
  obtain ⟨G, hG, hd⟩ := Metric.mem_closure_iff.1 (hcd (a', b') hF) (η / 2) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / η)
  have hm' : 1 / ((m : ℝ) + 1) ≤ η / 2 := by
    rw [div_lt_iff₀ hη] at hm
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  filter_upwards [hNP (⟨(a', b'), ⟨G, hG⟩⟩, m)] with ħ hħ
  refine Fol.mono (Fol.near hħ (fun t ht j => ?_) (by linarith)) ha2.le hb1.le
  have hr : (t, (j : ℝ) * (L / (((N ħ : ℕ) : ℝ) + 1))) ∈ Icc (a' : ℝ) b' ×ˢ Icc (0 : ℝ) L := ⟨ht, site_mem hL j⟩
  have h1 := z5 (a', b') ⟨G, hG⟩ ⟨_, hr⟩
  have h2 : dist (F ⟨_, hr⟩) (G ⟨_, hr⟩) ≤ dist F G := ContinuousMap.dist_apply_le_dist _
  rw [dist_comm, dist_eq_norm] at h2
  have h3 : ‖Zf (a', b') ⟨G, hG⟩ (t, (j : ℝ) * (L / (((N ħ : ℕ) : ℝ) + 1))) - Z (t, (j : ℝ) * (L / (((N ħ : ℕ) : ℝ) + 1)))‖ ≤ dist F G := by
    rw [← h1]; exact h2
  exact h3.trans (by linarith)

/-! ## 4. The theorem -/

/-- The expectation of a field in a state that follows a wave map. -/
theorem expect_follow {L : ℝ} (hL : 0 < L) {n : ℕ} {f : ℕ → Obs} {v : ℕ} {h : Test L} {w : ℝ → ℍ} {H ε η η₀ : ℝ} (hH : ∀ x ∈ Icc (0 : ℝ) L, |h.1 x| ≤ H) (hε : 0 ≤ ε)
    (hη : η ≤ η₀) (hf : ∀ x ∈ Icc (0 : ℝ) L, ∀ z : ℍ, ‖(z : ℂ) - w x‖ < η₀ → |(f v).1 z - (f v).1 (w x)| < ε) {ψ : HN (n + 1)} (hψ : ‖ψ‖ = 1)
    (hfar : ‖indV (measurableSet_far η fun j : Fin (n + 1) => (w (j * (L / (n + 1))) : ℂ)) ψ‖ ≤ η) :
    ‖⟪ψ, phaseOp (smear L (fun _ => f) n v h) ψ⟫_ℂ -
      Complex.exp (((∑ j : Fin (n + 1), L / ((n : ℝ) + 1) * (h.1 (j * (L / (n + 1))) * (f v).1 (w (j * (L / (n + 1))))) : ℝ) : ℂ) * Complex.I)‖ ≤ L * H * ε + 2 * η := by
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0 ⟨le_rfl, hL.le⟩)
  refine expect_near hψ (by positivity) hfar fun z hz => ?_
  rw [smear_apply, ← Finset.sum_sub_distrib]
  have hj : ∀ j : Fin (n + 1), |L / ((n : ℝ) + 1) * h.1 (j * (L / (n + 1))) * (f v).1 (z j) - L / ((n : ℝ) + 1) * (h.1 (j * (L / (n + 1))) * (f v).1 (w (j * (L / (n + 1)))))| ≤
      L / ((n : ℝ) + 1) * (H * ε) := fun j => by
    have h1 : ‖(z j : ℂ) - w (j * (L / (n + 1)))‖ < η₀ := by
      by_contra hc
      exact hz ⟨j, hη.trans (not_lt.1 hc)⟩
    rw [show L / ((n : ℝ) + 1) * h.1 (j * (L / (n + 1))) * (f v).1 (z j) - L / ((n : ℝ) + 1) * (h.1 (j * (L / (n + 1))) * (f v).1 (w (j * (L / (n + 1))))) =
      L / ((n : ℝ) + 1) * (h.1 (j * (L / (n + 1))) * ((f v).1 (z j) - (f v).1 (w (j * (L / (n + 1)))))) by ring, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hH _ (site_mem hL j)) (hf _ (site_mem hL j) _ h1).le (abs_nonneg _) hH0) (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp

/-- **States that sit on a wave map with any accuracy give its fields in the limit.** At each accuracy the states may have a further property `Good`; then the states that are chosen have it too, for small `ħ`. -/
theorem states_of_follow {L : ℝ} (hL : 0 < L) {N : ℝ → ℕ} (hN : Tendsto N (𝓝[>] 0) atTop) {κ : Type u} (T : WaveSystem κ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {w : ℝ × ℝ → ℍ} {T0 τ₀ τ₁ : ℝ} (hW : IsWave L T0 fun r => (w r : ℂ)) (h0 : T0 < τ₀)
    (Good : ∀ ħ, HN (N ħ + 1) → Prop) (hall : ∀ η : ℝ, 0 < η → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ x : HN (N ħ + 1), ‖x‖ = 1 ∧
      (∀ t ∈ Icc τ₀ τ₁, ‖indV (measurableSet_far η (smp L (N ħ) (fun r => (w r : ℂ)) t)) (V ħ (N ħ) t 0 x)‖ ≤ η) ∧ Good ħ x) :
    ∃ x : ∀ ħ, HN (N ħ + 1), (∀ ħ, ‖x ħ‖ = 1) ∧ (∀ᶠ ħ in 𝓝[>] (0 : ℝ), Good ħ (x ħ)) ∧ ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L),
      Tendsto (fun ħ => ⟪x ħ, (latGowdy T L ħ (N ħ) f (V ħ (N ħ))).W τ v h (x ħ)⟫_ℂ) (𝓝[>] 0) (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (w (τ, θ)) : ℝ) : ℂ) * Complex.I))) := by
  classical
  -- states that follow it better and better
  obtain ⟨m, hm, hmF⟩ := diagonal_nat (P := fun _ k ħ => ∃ x : HN (N ħ + 1), ‖x‖ = 1 ∧
      (∀ t ∈ Icc τ₀ τ₁, ‖indV (measurableSet_far (1 / ((k : ℝ) + 1)) (smp L (N ħ) (fun r => (w r : ℂ)) t)) (V ħ (N ħ) t 0 x)‖ ≤ 1 / ((k : ℝ) + 1)) ∧ Good ħ x) fun _ => ⟨0, fun k _ => hall _ (by positivity)⟩
  have hmF := hmF 0
  set x : ∀ ħ : ℝ, HN (N ħ + 1) := fun ħ => if hh : ∃ x : HN (N ħ + 1), ‖x‖ = 1 ∧
      (∀ t ∈ Icc τ₀ τ₁, ‖indV (measurableSet_far (1 / ((m ħ : ℝ) + 1)) (smp L (N ħ) (fun r => (w r : ℂ)) t)) (V ħ (N ħ) t 0 x)‖ ≤ 1 / ((m ħ : ℝ) + 1)) ∧ Good ħ x then
    Classical.choose hh else vac T (N ħ + 1) (eps_nonneg (gRen (fun _ _ => 1) ħ) (N ħ) 0) with hx
  have nx : ∀ ħ, ‖x ħ‖ = 1 := fun ħ => by
    simp only [hx]
    split_ifs with hh
    · exact (Classical.choose_spec hh).1
    · exact norm_vac T _ _
  refine ⟨x, nx, ?_, fun τ hτ v h => ?_⟩
  · filter_upwards [hmF] with ħ hh
    simp only [hx, dif_pos hh]
    exact (Classical.choose_spec hh).2.2
  have hτ0 : T0 < τ := h0.trans_le hτ.1
  -- the solution at the time `τ`
  have hwc : Continuous fun θ => w (τ, θ) := by
    rw [UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuous_iff]
    refine continuous_iff_continuousAt.2 fun θ => ?_
    exact ((hW.smooth (τ, θ) hτ0).continuousAt).comp (f := fun θ : ℝ => (τ, θ)) (by fun_prop)
  have hhc : Continuous h.1 := h.2.1.continuous
  set Φ : ℕ → ℝ := fun n => ∑ j : Fin (n + 1), L / ((n : ℝ) + 1) * (h.1 (j * (L / (n + 1))) * (f v).1 (w (τ, j * (L / (n + 1))))) with hΦ
  have hΦlim : Tendsto (fun ħ => Φ (N ħ)) (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (w (τ, θ)))) := by
    exact (tendsto_riemann hL (hhc.mul ((f v).1.continuous.comp hwc))).comp hN
  have hexp : Tendsto (fun ħ => Complex.exp ((Φ (N ħ) : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (w (τ, θ)) : ℝ) : ℂ) * Complex.I))) :=
    ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).tendsto _).comp hΦlim
  -- the expectation against the solution
  obtain ⟨H, hH⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn hhc.continuousOn
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 ⟨le_rfl, hL.le⟩)
  have hdiff : Tendsto (fun ħ => ⟪x ħ, (latGowdy T L ħ (N ħ) f (V ħ (N ħ))).W τ v h (x ħ)⟫_ℂ - Complex.exp ((Φ (N ħ) : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨η₀, hη₀, hmod⟩ := modulus (f v).1.continuous ((isCompact_Icc (a := (0 : ℝ)) (b := L)).image hwc) (show 0 < ε / (2 * (L * H + 1)) by positivity)
    have hmη : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), 1 / ((m ħ : ℝ) + 1) < min η₀ (ε / 8) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm).eventually (gt_mem_nhds (show 0 < min η₀ (ε / 8) by positivity))
    filter_upwards [self_mem_nhdsWithin, hmF, hmη] with ħ hħ hF hsmall
    have hħ : 0 < ħ := hħ
    have hxs : ∀ t ∈ Icc τ₀ τ₁, ‖indV (measurableSet_far (1 / ((m ħ : ℝ) + 1)) (smp L (N ħ) (fun r => (w r : ℂ)) t)) (V ħ (N ħ) t 0 (x ħ))‖ ≤ 1 / ((m ħ : ℝ) + 1) := by
      have := (Classical.choose_spec hF).2.1
      simp only [hx, dif_pos hF]
      exact this
    have hflow := hV ħ hħ (N ħ)
    have e1 : ⟪x ħ, (latGowdy T L ħ (N ħ) f (V ħ (N ħ))).W τ v h (x ħ)⟫_ℂ = ⟪V ħ (N ħ) τ 0 (x ħ), phaseOp (smear L (fun _ => f) (N ħ) v h) (V ħ (N ħ) τ 0 (x ħ))⟫_ℂ := by
      have e2 : V ħ (N ħ) 0 τ (V ħ (N ħ) τ 0 (x ħ)) = x ħ := by
        have := congrArg (fun S : HN (N ħ + 1) ≃ₗᵢ[ℂ] HN (N ħ + 1) => S (x ħ)) (hflow.comp 0 τ 0)
        rw [hflow.refl] at this
        exact this
      have e3 := (V ħ (N ħ) 0 τ).inner_map_map (V ħ (N ħ) τ 0 (x ħ)) (phaseOp (smear L (fun _ => f) (N ħ) v h) (V ħ (N ħ) τ 0 (x ħ)))
      rw [e2] at e3
      exact e3
    have h3 := expect_follow hL (n := N ħ) (f := f) (v := v) (h := h) (w := fun θ => w (τ, θ)) (H := H) (ε := ε / (2 * (L * H + 1))) (η := 1 / ((m ħ : ℝ) + 1)) (η₀ := η₀)
      (fun x hx => hH x hx) (by positivity) (hsmall.le.trans (min_le_left _ _)) (fun θ hθ z hz => hmod _ ⟨θ, hθ, rfl⟩ z hz) (ψ := V ħ (N ħ) τ 0 (x ħ))
      (by rw [LinearIsometryEquiv.norm_map, nx]) (hxs τ hτ)
    rw [dist_zero_right, e1]
    refine h3.trans_lt ?_
    have h4 : L * H * (ε / (2 * (L * H + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hL.le hH0]
    have h5 := hsmall.trans_le (min_le_right _ _)
    linarith
  have h6 := hdiff.add hexp
  rw [zero_add] at h6
  exact h6.congr fun ħ => sub_add_cancel _ _

/-- The states of a Gowdy metric in the table, from states that sit on the wave map. -/
theorem states_of_metric {L : ℝ} (hL : 0 < L) {N : ℝ → ℕ} (hN : Tendsto N (𝓝[>] 0) atTop) {κ : Type u} (T : WaveSystem κ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {P P' : Coord 2 → ℝ} {T0 τ₀ τ₁ : ℝ} {g : W} (hW : IsWave L T0 fun r => ((g • gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ))
    (h0 : T0 < τ₀) (Good : ∀ ħ, HN (N ħ + 1) → Prop) (hall : ∀ η : ℝ, 0 < η → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ x : HN (N ħ + 1), ‖x‖ = 1 ∧
      (∀ t ∈ Icc τ₀ τ₁, ‖indV (measurableSet_far η (smp L (N ħ) (fun r => ((g • gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ)) t)) (V ħ (N ħ) t 0 x)‖ ≤ η) ∧ Good ħ x) :
    ∃ x : ∀ ħ, HN (N ħ + 1), (∀ ħ, ‖x ħ‖ = 1) ∧ (∀ᶠ ħ in 𝓝[>] (0 : ℝ), Good ħ (x ħ)) ∧ ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L),
      Tendsto (fun ħ => ⟪x ħ, (latGowdy T L ħ (N ħ) f (V ħ (N ħ))).W τ v h (x ħ)⟫_ℂ) (𝓝[>] 0)
        (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (gowdyPt P P' (Gowdy.pt τ θ)) : ℝ) : ℂ) * Complex.I))) := by
  obtain ⟨x, h1, h2, h3⟩ := states_of_follow hL hN T f V hV (w := fun r => g • gowdyPt P P' (Gowdy.pt r.1 r.2)) hW h0 Good hall
  refine ⟨x, h1, h2, fun τ hτ v h => ?_⟩
  have hint : (∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (gowdyPt P P' (Gowdy.pt τ θ))) = ∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (g • gowdyPt P P' (Gowdy.pt τ θ)) :=
    intervalIntegral.integral_congr fun θ _ => by show _ * _ = _ * _; rw [(f v).2 g]
  rw [hint]
  exact h3 τ hτ v h

/-- **A choice of the number of points that serves every wave map in the table satisfies `ClassicalLimit`.** -/
theorem classicalLimit_of_choice {L : ℝ} (hL : 0 < L) {N : ℝ → ℕ} (hN : Tendsto N (𝓝[>] 0) atTop)
    (hchoice : ∀ {Z : ℝ × ℝ → ℂ} {T0 a b : ℝ}, IsWave L T0 Z → T0 < a → a ≤ b → (∀ t ∈ Icc a b, ∀ θ, Z (t, θ) ∈ tileC) → ∀ η : ℝ, 0 < η → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), Fol.{u} L (N ħ) ħ a b Z η)
    {κ : Type u} (T : WaveSystem κ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) : ClassicalLimit L f fun ħ => latGowdy T L ħ (N ħ) f (V ħ (N ħ)) := by
  classical
  intro P P' lam T0 τ₀ τ₁ hP hP' hl pP pP' _ hvac h0 ⟨g, hg⟩
  by_cases hle : τ₀ ≤ τ₁
  swap
  · exact ⟨fun ħ => vac T (N ħ + 1) (eps_nonneg (gRen (fun _ _ => 1) ħ) (N ħ) 0), fun ħ _ => norm_vac T _ _, fun τ hτ => absurd (hτ.1.trans hτ.2) hle⟩
  -- the solution as a wave map in the table
  have hW : IsWave L T0 fun r => ((g • gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ) := isWave_smul g (isWave_of_vacuum hP hP' hl pP pP' hvac)
  have hall := hchoice hW h0 hle fun t ht θ => coe_mem_tileC.2 (hg t ht θ)
  obtain ⟨x, h1, -, h3⟩ := states_of_metric hL hN T f V hV hW h0 (fun _ _ => True) fun η hη => by
    filter_upwards [self_mem_nhdsWithin, hall η hη] with ħ hħ hF
    obtain ⟨x, a, b⟩ := hF T (V ħ (N ħ)) (hV ħ hħ (N ħ))
    exact ⟨x, a, b, trivial⟩
  exact ⟨x, fun ħ _ => h1 ħ, h3⟩

/-- **Every Gowdy solution of Einstein's vacuum equations in the table is a classical limit of the quantum lattices.** For every length `L` there is a number of points `N ħ`, tending to infinity as `ħ → 0`, such that for every wave system, all observables `f`
and all solutions `V` of the Schrödinger equation of the lattice with Planck's constant `ħ` and no renormalisation, the lattices with `N ħ + 1` points satisfy `Root.ClassicalLimit`: every Gowdy metric that solves Einstein's
vacuum equations, `P`, `P'` of class `C³`, `λ` of class `C²`, all periodic, during any time interval in which its points stay in one open copy of the table, is followed by unit states of the lattice in all fields at all these times. -/
theorem einstein_limit {L : ℝ} (hL : 0 < L) : ∃ N : ℝ → ℕ, Tendsto N (𝓝[>] 0) atTop ∧ ∀ {κ : Type u} (T : WaveSystem κ) (f : ℕ → Obs)
    (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)), (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) →
      ClassicalLimit L f fun ħ => latGowdy T L ħ (N ħ) f (V ħ (N ħ)) := by
  obtain ⟨N, hN, hchoice⟩ := exists_choice.{u} hL
  exact ⟨N, hN, fun T f V hV => classicalLimit_of_choice hL hN hchoice T f V hV⟩

/-- **Lattices of tables that satisfy `ClassicalLimit` exist**: a wave system, observables that separate the points of the table, evolutions of all the lattices, and the number of points `N ħ → ∞`. -/
theorem einstein_limit_exists {L : ℝ} (hL : 0 < L) : ∃ (T : WaveSystem ℕ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (N : ℝ → ℕ),
    Separating f ∧ (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) ∧ Tendsto N (𝓝[>] 0) atTop ∧
      ClassicalLimit L f fun ħ => latGowdy T L ħ (N ħ) f (V ħ (N ħ)) := by
  classical
  obtain ⟨T⟩ := exists_waveSystem
  obtain ⟨f, hf⟩ := exists_separating
  have key : ∀ ħ n, ∃ V, 0 < ħ → IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V := fun ħ n => by
    by_cases hħ : 0 < ħ
    · obtain ⟨V, hV⟩ := exists_gowdyFlow T (Z := fun _ _ => 1) (ħ := ħ) n (by simpa using hħ) hL
      exact ⟨V, fun _ => hV⟩
    · exact ⟨fun _ _ => 1, fun h => absurd h hħ⟩
  choose V hV using key
  obtain ⟨N, hN, h⟩ := einstein_limit.{0} hL
  exact ⟨T, f, V, N, hf, fun ħ hħ n => hV ħ n hħ, hN, h T f V fun ħ hħ n => hV ħ n hħ⟩

/-- **A gravitational wave that is followed.** On the circle of length `2π` the quantum lattices follow the metric `P = −τ + f(τ) cos θ`, `P' = 1/4` on every interval of times after `2π`, by states that depend on the interval. That this metric
solves Einstein's vacuum equations, has its points in the table at these times and is not the same at `θ = 0` and `θ = π` is `Root.wavy_vacuum_in_table`. -/
theorem wave_followed : ∃ (T : WaveSystem ℕ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (N : ℝ → ℕ),
    Separating f ∧ (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T (2 * Real.pi) (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) ∧ Tendsto N (𝓝[>] 0) atTop ∧
      ∀ τ₀ τ₁ : ℝ, 2 * Real.pi < τ₀ → ∃ x : ∀ ħ, HN (N ħ + 1), (∀ ħ, 0 < ħ → ‖x ħ‖ = 1) ∧ ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test (2 * Real.pi)),
        Tendsto (fun ħ => ⟪x ħ, (latGowdy T (2 * Real.pi) ħ (N ħ) f (V ħ (N ħ))).W τ v h (x ħ)⟫_ℂ) (𝓝[>] 0)
          (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..(2 * Real.pi), h.1 θ * (f v).1 (gowdyPt (Gowdy.wavyP (-1)) (fun _ => 1 / 4) (Gowdy.pt τ θ)) : ℝ) : ℂ) * Complex.I))) := by
  obtain ⟨T, f, V, N, h1, h2, h3, h4⟩ := einstein_limit_exists (L := 2 * Real.pi) (by positivity)
  refine ⟨T, f, V, N, h1, h2, h3, fun τ₀ τ₁ h0 => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := wavy_vacuum_in_table 0 τ₀ τ₁ h0
  exact h4 (Gowdy.wavyP (-1)) (fun _ => 1 / 4) (Gowdy.wavyL (-1)) 0 τ₀ τ₁ a1 a2 a3 a4 (fun _ _ _ => rfl) a5 a6 (lt_trans (by positivity) h0) a7

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.fol_of_wave
#print axioms RH.GravityLaw.EinsteinLimit.exists_choice
#print axioms RH.GravityLaw.EinsteinLimit.einstein_limit
#print axioms RH.GravityLaw.EinsteinLimit.einstein_limit_exists
#print axioms RH.GravityLaw.EinsteinLimit.wave_followed
