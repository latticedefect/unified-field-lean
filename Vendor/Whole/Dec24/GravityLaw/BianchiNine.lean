import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Su2
import Vendor.Whole.Dec24.GravityLaw.BianchiNine.HalfPlane
import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Realise
import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Equal
import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Attractor

/-!
# The table of the billiard from Einstein's equations: vacuum Bianchi IX

The files of `BianchiNine/`: `Frame` (curvature in a moving frame), `Metric`, `Su2` (the metric and its forms), `Vacuum` (the field
equations), `Walls` (the table), `Flow`, `Decay`, `Slow` (estimates toward the singularity), `SharpWall`, `Limit`, `Billiard`, `Approach`
(limits of rescaled solutions), `Existence`, `Realise`, `HalfPlane`, `Cusp`, `Equal` (which solutions stay at a corner), `VolTime`, `Cone`
(the limits in volume time and their geodesic), `Attractor`.

* `table_of_bianchiNine`: the walls of the potential, the reflections and the relabellings of the axes give the record's group `W` and
  tile. `configuration_space`: the closed tile is the space of the directions `−b` in the big table up to relabelling.
* `singular_iff_expanding`: the volume tends to `0` as `t → −∞` exactly when it grows at one time.
* `approach`: every sequence of units of length `ℓ n → ∞` has a subsequence along which `−b/ℓ`, as a function of the volume time, converges
  to a billiard in the cone; from a time inside the cone on, the points `(x, y)` of `−b` converge to one geodesic of the half-plane folded
  into the record's tile by `W`.
* `approach_inside_iff`: a solution has a limit inside the cone exactly when no two of its scale factors are equal.
* `attractor`: for such a solution the products `e^(2(bᵢ + bⱼ))/(∑ b')²` tend to `0`.
* `every_start`: every point inside the walls and every direction is the start of a limit of some sequence of vacuum solutions.

On the proof path: it derives the record's billiard, on which its waves live, from Einstein's equations near a singularity.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiNine

open RH.GravityLaw
open RH.GravityLaw.DeWittWave
open RH.GravityLaw.TwoDim (toCoord)
open RH.WallLattice (reflect3 wall3)
open RH.BilliardBound (W tile)
open Real (exp log)
open UpperHalfPlane Filter Set
open scoped BigOperators Topology

/-! ## 1. The table -/

/-- **The table of vacuum Bianchi IX.** With `b = −β(s, z)`:
1. as `s → ∞` the potential of the vacuum equations tends to `0` at the points `z` of the big table and to `+∞` beyond any of its walls;
2. the first wall is the wall `β₁ = 0` of the record's table, the others are its images under the permutations of the axes;
3. the reflection of the DeWitt form in the `i`-th wall is the map `wallRefl i` of the half-plane;
4. the wall reflections and the two transpositions of the axes generate `RH.BilliardBound.W`, whose fundamental domain is
   `RH.BilliardBound.tile`;
5. a point of the big table off the symmetry walls is carried into the tile by exactly one relabelling of the axes. -/
theorem table_of_bianchiNine :
    ((∀ z ∈ bigTable, Tendsto (fun s => wallPot (-betaOf s z)) atTop (𝓝 0)) ∧
      ∀ z i, betaOf 1 z i < 0 → Tendsto (fun s => wallPot (-betaOf s z)) atTop atTop) ∧
    (curvWall 0 = wall3 0 ∧ ∀ (σ : Equiv.Perm (Fin 3)) i, (fun j => curvWall (σ i) (σ j)) = curvWall i) ∧
    (∀ i s z, betaOf s (wallRefl i z) = reflect3 (curvWall i) (betaOf s z)) ∧
    (Subgroup.closure gens = W ∧
      MeasureTheory.IsFundamentalDomain W tile (MeasureTheory.volume : MeasureTheory.Measure ℍ)) ∧
    ∀ z ∈ bigTable, Function.Injective (betaOf 1 z) → ∃! g : Equiv.Perm ℍ, g ∈ relabelGroup ∧ g z ∈ tile :=
  ⟨⟨fun _ hz => wallPot_tendsto_zero hz, fun _ _ hz => wallPot_tendsto_atTop hz⟩, ⟨curvWall_zero, curvWall_relabel⟩,
    beta_wallRefl, ⟨closure_eq_W, RH.BilliardBound.isFundamentalDomain_tile⟩, fun _ hz hne => exists_unique_relabel hz hne⟩

/-- **The configuration space.** For scale factors `b` with `−b` in the closed big table, `−bᵢ ≥ 0`, inside the cone:
1. the point `foldPt (−b)` of the half-plane lies in the closed tile, and it is the point of `−b` moved by an element of the relabelling
   group, which is contained in `RH.BilliardBound.W`;
2. two sets of scale factors have the same point exactly when `−b' = c (−b) ∘ σ`, `c > 0`, `σ` a permutation of the axes;
3. every point of the closed tile occurs;
4. relabelling the axes by `σ` carries vacuum Bianchi IX metrics to vacuum Bianchi IX metrics. -/
theorem configuration_space :
    (∀ b : Fin 3 → ℝ, (∀ i, 0 ≤ (-b) i) → dewitt (-b) < 0 →
      foldPt (-b) ∈ closedTile ∧ ∃ g ∈ relabelGroup, g ∈ W ∧ foldPt (-b) = g (planePt (-b))) ∧
    (∀ b b' : Fin 3 → ℝ, (∀ i, 0 ≤ (-b) i) → dewitt (-b) < 0 → (∀ i, 0 ≤ (-b') i) → dewitt (-b') < 0 →
      (foldPt (-b) = foldPt (-b') ↔ ∃ (σ : Equiv.Perm (Fin 3)) (c : ℝ), 0 < c ∧ ∀ i, (-b') i = c * (-b) (σ i))) ∧
    (∀ z ∈ closedTile, ∃ b : Fin 3 → ℝ, (∀ i, 0 ≤ (-b) i) ∧ dewitt (-b) < 0 ∧ foldPt (-b) = z) ∧
    ∀ (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → ℝ → ℝ) (I : Set ℝ), IsOpen I → (∀ i, ContDiffOn ℝ 2 (b i) I) →
      IsVacuum (mixmasterMetric b) (eulerSlab I) → IsVacuum (mixmasterMetric fun i => b (σ i)) (eulerSlab I) := by
  refine ⟨fun b hb hin => ?_, fun b b' hb hin hb' hin' => foldPt_eq_iff hb hin hb' hin', fun z hz => ?_,
    fun σ b I hI hb hV => isVacuum_relabel σ hI hb hV⟩
  · obtain ⟨h1, g, hg, h2⟩ := foldPt_mem hb hin
    exact ⟨h1, g, hg, relabelGroup_le hg, h2⟩
  · obtain ⟨h1, h2, h3⟩ := foldPt_surj hz
    exact ⟨-betaOf 1 z, by simpa using h1, by rwa [neg_neg], by rwa [neg_neg]⟩

/-! ## 2. The billiard in the half-plane -/

/-- **A billiard inside the cone, in the half-plane.** Its point `planePt (B τ)` moves, between two times without a wall, on one geodesic of
`(dx² + dy²)/y²`, of unit speed in `log s`; it meets one wall at a time; at the `i`-th wall it leaves on the image under `wallRefl i` of
the continuation of its geodesic; `∑ B` grows at a positive rate on every bounded interval. -/
structure PlaneBilliard (B : Fin 3 → ℝ → ℝ) : Prop where
  inside : ∀ τ, 0 ≤ τ → dewitt (fun i => B i τ) < 0
  grows : ∀ A, ∃ c > 0, ∀ s t, 0 ≤ s → s ≤ t → t ≤ A →
    c * (t - s) ≤ (B 0 t + B 1 t + B 2 t) - (B 0 s + B 1 s + B 2 s)
  one_wall : ∀ τ, 0 ≤ τ → ∀ i, B i τ = 0 → ∀ j, j ≠ i → 0 < B j τ
  free : ∀ s t, 0 ≤ s → s < t → (∀ τ ∈ Ioo s t, ∀ i, 0 < B i τ) → ∃ γ : ℝ → Coord 2, UnitGeodesic γ ∧
    ∀ τ ∈ Icc s t, toCoord (planePt fun i => B i τ) = γ (log (sOf fun i => B i τ))
  bounce : ∀ τ₀, 0 < τ₀ → ∀ i, B i τ₀ = 0 → ∃ ε > 0, ∃ v : Fin 3 → ℝ, ∃ γ : ℝ → Coord 2, dewitt v = 0 ∧ v i ≤ 0 ∧
    UnitGeodesic γ ∧
    (∀ τ, |τ - τ₀| ≤ ε → toCoord (planePt fun j => B j τ₀ + v j * (τ - τ₀)) =
      γ (log (sOf fun j => B j τ₀ + v j * (τ - τ₀)))) ∧
    (∀ τ ∈ Icc (τ₀ - ε) τ₀, (fun j => B j τ) = fun j => B j τ₀ + v j * (τ - τ₀)) ∧
    ∀ τ ∈ Icc τ₀ (τ₀ + ε), planePt (fun j => B j τ) = wallRefl i (planePt fun j => B j τ₀ + v j * (τ - τ₀))

/-- A billiard that stays inside the cone and does not stop is a billiard of the half-plane. -/
theorem IsBilliard.plane {B : Fin 3 → ℝ → ℝ} (hB : IsBilliard B) (hin : ∀ τ, 0 ≤ τ → dewitt (fun i => B i τ) < 0)
    (hgrow : ∀ A, ∃ c > 0, ∀ s t, 0 ≤ s → s ≤ t → t ≤ A →
      c * (t - s) ≤ (B 0 t + B 1 t + B 2 t) - (B 0 s + B 1 s + B 2 s)) : PlaneBilliard B := by
  have hlt : ∀ s t, 0 ≤ s → s < t → B 0 s + B 1 s + B 2 s < B 0 t + B 1 t + B 2 t := fun s t hs hst => by
    obtain ⟨c, hc, h⟩ := hgrow t
    have h1 := h s t hs hst.le le_rfl
    linarith [mul_pos hc (sub_pos.2 hst)]
  exact ⟨hin, hgrow, fun τ hτ i hi => hB.one_wall hτ (hin τ hτ) hi,
    fun s t hs hst hpos => hB.plane_free hs hst hpos (fun τ hτ => hin τ (hs.trans hτ.1)) (hlt s t hs hst),
    fun τ₀ hτ₀ i hi => hB.plane_bounce hτ₀ (hin τ₀ hτ₀.le) (fun s hs hst => hlt s τ₀ hs hst) hi⟩

/-- The point of the half-plane depends continuously on the scale factors in the nappe. -/
theorem tendsto_planePt {u : ℕ → Coord 3} {v : Coord 3} (hv : v ∈ nappe) (h : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => planePt (u n)) atTop (𝓝 (planePt v)) := by
  have h01 : v 0 + v 1 ≠ 0 := (nappe_add_pos hv).ne'
  have hi : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (v i)) := fun i => (tendsto_pi_nhds.1 h) i
  have hs : Tendsto (fun n => sOf (u n)) atTop (𝓝 (sOf v)) :=
    (Real.continuous_sqrt.tendsto _).comp ((((hi 0).mul (hi 1)).add ((hi 1).mul (hi 2))).add ((hi 2).mul (hi 0)))
  have hx : Tendsto (fun n => xOf (u n)) atTop (𝓝 (xOf v)) := (hi 0).div ((hi 0).add (hi 1)) h01
  have hy : Tendsto (fun n => yOf (u n)) atTop (𝓝 (yOf v)) := hs.div ((hi 0).add (hi 1)) h01
  have hev : ∀ᶠ n in atTop, u n ∈ nappe := h.eventually (isOpen_nappe.mem_nhds hv)
  rw [UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff]
  have e : ((planePt v : ℍ) : ℂ) = ⟨xOf v, yOf v⟩ := Complex.ext (planePt_re hv) (planePt_im hv)
  rw [e]
  have h2 : Tendsto (fun n => (xOf (u n) : ℂ) + yOf (u n) * Complex.I) atTop (𝓝 (xOf v + yOf v * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto _).comp hx).add (((Complex.continuous_ofReal.tendsto _).comp hy).mul_const _)
  rw [Complex.mk_eq_add_mul_I]
  refine h2.congr' ?_
  filter_upwards [hev] with n hn
  rw [← Complex.mk_eq_add_mul_I]
  exact (Complex.ext (planePt_re hn) (planePt_im hn)).symm

/-! ## 3. The approach to the singularity -/

section

variable {b : Fin 3 → ℝ → ℝ} {t₀ : ℝ} (hb : ∀ i, ContDiffOn ℝ 2 (b i) (Iio t₀))
  (hV : IsVacuum (mixmasterMetric b) (eulerSlab (Iio t₀)))

include hb hV

/-- **The singularity at `t → −∞`**: for a vacuum Bianchi IX metric on `t < t₀` the volume `e^(∑ b)` tends to `0` as `t → −∞` exactly when
it grows at one time. -/
theorem singular_iff_expanding :
    Tendsto (fun t => ∑ i, b i t) atBot atBot ↔ ∃ t₁ < t₀, 0 < ∑ i, deriv (b i) t₁ := by
  constructor
  · intro hs
    by_contra hcon
    push Not at hcon
    have hd : ∀ t < t₀, HasDerivAt (fun t => ∑ i, b i t) (∑ i, deriv (b i) t) t := fun t ht =>
      HasDerivAt.fun_sum fun i _ =>
        (((hb i).contDiffAt (isOpen_Iio.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
    obtain ⟨t, h1, h2⟩ := ((hs.eventually_lt_atBot (∑ i, b i (t₀ - 1))).and (eventually_le_atBot (t₀ - 1))).exists
    have hlt := sub_one_lt t₀
    have h3 := mvt_le (C := 0) (fun x hx => hd x (hx.2.trans_lt hlt)) (fun x hx => hcon x (hx.2.trans_lt hlt))
      (left_mem_Icc.2 h2) (right_mem_Icc.2 h2) h2
    linarith
  · rintro ⟨t₁, ht₁, h1⟩
    have h := (IsMixmaster.flow_of_expanding hb ((bianchiNine_gauge_isVacuum_iff isOpen_Iio hb).1 hV) ht₁ h1).sumB_tendsto
    exact h.congr fun t => by rw [Fin.sum_univ_three, sumB]

/-- `X` is the limit of the scale factors `−b` in units of length `ℓ n`, as functions of the volume time `l`, uniformly on every
`[a, A]`, `0 < a`. -/
def BlowLimit (b : Fin 3 → ℝ → ℝ) (t₁ : ℝ) (ℓ : ℕ → ℝ) (X : Fin 3 → ℝ → ℝ) : Prop :=
  ∀ i a A, 0 < a → TendstoUniformlyOn (fun n l => -b i (volTime b t₁ (ℓ n * l)) / ℓ n) (X i) atTop (Icc a A)

omit hb hV in
theorem BlowLimit.pointwise {t₁ : ℝ} {ℓ : ℕ → ℝ} {X : Fin 3 → ℝ → ℝ} (h : BlowLimit b t₁ ℓ X) (i : Fin 3) (l : ℝ) (hl : 0 < l) :
    Tendsto (fun n => blow b t₁ (ℓ n) i l) atTop (𝓝 (X i l)) :=
  (h i l l hl).tendsto_at (left_mem_Icc.2 le_rfl)

/-- **Vacuum Bianchi IX approaches the billiard of the record's table at the singularity.** Let `b` be of class `C²` on `t < t₀`, let the
Bianchi IX metric in the gauge `N = e^(∑ b)` solve Einstein's vacuum equations there, and let its volume grow at the time `t₁`
(equivalently, `singular_iff_expanding`, let `t → −∞` be a singularity of zero volume). `volTime b t₁ s` is the time before `t₁` at which
the volume is `e^(−s)`; it tends to `−∞` as `s → ∞`. Then

* every sequence `ℓ n → ∞` of units of length has a subsequence along which `−b/ℓ n`, as a function of the volume time `l = s/ℓ n`, has a
  limit `X`;
* every such limit is a billiard in the cone (`ConeBilliard`): `∑ X = l`, `Xᵢ ≥ 0`, null straight lines where all `Xᵢ > 0`, the
  reflection of the DeWitt form at `Xᵢ = 0`;
* if `X` is inside the cone at `l₁`, then for all `l ≥ l₁` the points of the half-plane of `−b` converge to the point of `X`, and there is
  one geodesic `γ` of `(dx² + dy²)/y²` of unit speed such that the point of `X`, moved into the closed tile by ordering the axes, is
  `g (γ (log s))`, `g ∈ RH.BilliardBound.W`, `s` the DeWitt radius of `X`;
* if `X` is not inside the cone at `l₁`, it ran along one corner of the table until then: `X(l) = l eₖ` for `l ≤ l₁`. -/
theorem approach {t₁ : ℝ} (ht₁ : t₁ < t₀) (h1 : 0 < ∑ i, deriv (b i) t₁) :
    Tendsto (volTime b t₁) atTop atBot ∧
    (∀ᶠ s in atTop, volTime b t₁ s < t₁ ∧ ∑ i, b i (volTime b t₁ s) = -s) ∧
    (∀ ℓ : ℕ → ℝ, Tendsto ℓ atTop atTop → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ X, BlowLimit b t₁ (ℓ ∘ φ) X) ∧
    ∀ (ℓ : ℕ → ℝ) (X : Fin 3 → ℝ → ℝ), Tendsto ℓ atTop atTop → BlowLimit b t₁ ℓ X → ConeBilliard X ∧
      (∀ l₁, 0 < l₁ → ¬ dewitt (fun i => X i l₁) < 0 → ∃ k, ∀ l, 0 < l → l ≤ l₁ → X k l = l ∧ ∀ j, j ≠ k → X j l = 0) ∧
      ∀ l₁, 0 < l₁ → dewitt (fun i => X i l₁) < 0 →
        (∀ l, l₁ ≤ l → Tendsto (fun n => planePt fun i => -b i (volTime b t₁ (ℓ n * l))) atTop
          (𝓝 (planePt fun i => X i l))) ∧
        ∃ γ : ℝ → Coord 2, UnitGeodesic γ ∧ ∀ l, l₁ ≤ l → foldPt (fun i => X i l) ∈ closedTile ∧ ∃ g ∈ W, ∃ z : ℍ,
          toCoord z = γ (log (sOf fun i => X i l)) ∧ foldPt (fun i => X i l) = g z := by
  have h := IsMixmaster.flow_of_expanding hb ((bianchiNine_gauge_isVacuum_iff isOpen_Iio hb).1 hV) ht₁ h1
  refine ⟨h.volTime_tendsto, ?_, fun ℓ hℓ => h.exists_blow_limit hℓ, fun ℓ X hℓ hX => ?_⟩
  · filter_upwards [eventually_ge_atTop (-sumB b (t₁ - 1))] with s hs
    obtain ⟨a1, a2⟩ := h.volTime_spec (sub_one_lt t₁) hs
    exact ⟨a1.trans_lt (sub_one_lt t₁), by rw [Fin.sum_univ_three]; exact a2⟩
  · have hX' := hX.pointwise
    have hC := h.coneBilliard hℓ hX'
    refine ⟨hC, fun l₁ hl₁ hin => hC.corner hin hl₁, fun l₁ hl₁ hin => ⟨fun l hl => ?_, hC.tile_geodesic hl₁ hin⟩⟩
    have hl0 := hl₁.trans_le hl
    have hmem : (fun i => X i l) ∈ nappe := mem_nappe_of_nonneg (hC.nonneg l hl0) ((hC.deeper hl₁ hl).trans_lt hin)
    refine (tendsto_planePt hmem (tendsto_pi_nhds.2 fun i => hX' i l hl0)).congr' ?_
    filter_upwards [hℓ.eventually_gt_atTop 0] with n hn
    rw [← planePt_smul (inv_pos.2 hn) fun i => -b i (volTime b t₁ (ℓ n * l))]
    congr 1
    funext i
    rw [blow, div_eq_inv_mul]

/-- Scale factors that differ at some time differ at some time before `t₁`. -/
theorem unequal_before {t₁ : ℝ} (ht₁ : t₁ < t₀) {i j : Fin 3} (hij : i ≠ j) (hne : ∃ t < t₀, b i t ≠ b j t) :
    ∃ t < t₁, b i t ≠ b j t := by
  by_contra hcon
  push Not at hcon
  have hm := (bianchiNine_gauge_isVacuum_iff isOpen_Iio hb).1 hV
  have d1 : ∀ t < t₀, ∀ k, HasDerivAt (b k) (deriv (b k) t) t := fun t ht k =>
    (((hb k).contDiffAt (isOpen_Iio.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have d2 : ∀ t < t₀, ∀ k, HasDerivAt (deriv (b k)) (wallForce (fun m => b m t) k) t := fun t ht k => by
    rw [← (hm t ht).2 k]
    exact (RH.GravityLaw.Kasner.differentiableAt_deriv ((hb k).contDiffAt (isOpen_Iio.mem_nhds ht))).hasDerivAt
  have hperm : ∀ i j : Fin 3, i ≠ j → ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by decide
  obtain ⟨σ, s0, s1⟩ := hperm i j hij
  have ht2 : t₁ - 1 < t₁ := sub_one_lt t₁
  have ht2' := ht2.trans ht₁
  have hv : deriv (b i) (t₁ - 1) = deriv (b j) (t₁ - 1) := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Iio_mem_nhds ht2] with t ht using hcon t ht
  have h0 : gapE (fun k => b (σ k)) (fun k => deriv (b (σ k))) (t₁ - 1) = 0 := by
    simp only [gapE, s0, s1, hv, hcon _ ht2]; ring
  have := equal_everywhere (b := fun k => b (σ k)) (v := fun k => deriv (b (σ k))) ht2' (fun t ht k => d1 t ht (σ k))
    (fun t ht k => by rw [wallForce_relabel σ fun m => b m t]; exact d2 t ht (σ k)) h0
  obtain ⟨t, ht, htne⟩ := hne
  exact htne (by simpa only [s0, s1] using this t ht)

/-- **Which solutions approach the billiard inside the table**: a vacuum Bianchi IX metric has a limit `X` as in `approach` that is inside
the cone at `l = 1`, and so moves on one folded geodesic from then on, exactly when no two of its scale factors are equal. -/
theorem approach_inside_iff {t₁ : ℝ} (ht₁ : t₁ < t₀) (h1 : 0 < ∑ i, deriv (b i) t₁) :
    (∃ (ℓ : ℕ → ℝ) (X : Fin 3 → ℝ → ℝ), Tendsto ℓ atTop atTop ∧ BlowLimit b t₁ ℓ X ∧ dewitt (fun i => X i 1) < 0) ↔
      ∀ i j, i ≠ j → ∃ t < t₀, b i t ≠ b j t := by
  have h := IsMixmaster.flow_of_expanding hb ((bianchiNine_gauge_isVacuum_iff isOpen_Iio hb).1 hV) ht₁ h1
  constructor
  · rintro ⟨ℓ, X, hℓ, hX, hin⟩ i j hij
    by_contra hcon
    push Not at hcon
    obtain ⟨hi, hj, -⟩ := h.equal_limit hij (fun t ht => hcon t (ht.trans ht₁)) hℓ hX.pointwise one_pos
    exact absurd (one_zero (((h.coneBilliard hℓ hX.pointwise).nonneg) 1 one_pos) hin hi j hij.symm) (by rw [hj]; exact lt_irrefl _)
  · intro hne
    obtain ⟨κ, hκ, hfreq⟩ := h.off_cusp fun i j hij => unequal_before hb hV ht₁ hij (hne i j hij)
    obtain ⟨t, ht, htd⟩ := Filter.exists_seq_forall_of_frequently (hfreq.and_eventually (eventually_lt_atBot t₁))
    have hℓ : Tendsto (fun n => -sumB b (t n)) atTop atTop := h.vol_tendsto.comp ht
    obtain ⟨φ, hφ, X, hX⟩ := h.exists_blow_limit hℓ
    have hX' : BlowLimit b t₁ (fun n => -sumB b (t (φ n))) X := hX
    refine ⟨_, X, hℓ.comp hφ.tendsto_atTop, hX', ?_⟩
    have hp := fun i => hX'.pointwise i 1 one_pos
    have h2 : Tendsto (fun n => dewitt fun i => blow b t₁ (-sumB b (t (φ n))) i 1) atTop (𝓝 (dewitt fun i => X i 1)) := by
      simp only [dewitt_eq]
      exact ((((hp 0).mul (hp 1)).add ((hp 1).mul (hp 2))).add ((hp 2).mul (hp 0))).const_mul (-2)
    refine (le_of_tendsto' h2 fun n => ?_).trans_lt (neg_lt_zero.2 hκ)
    have h3 := (htd (φ n)).1
    simp only [blow, mul_one, h.volTime_eq (htd (φ n)).2]
    exact h3

/-- **With two equal scale factors the limit is a corner of the table**: then every limit `X` of `approach` is `X(l) = l eₖ`, `k` the third
axis. -/
theorem approach_equal {t₁ : ℝ} (ht₁ : t₁ < t₀) (h1 : 0 < ∑ i, deriv (b i) t₁) {i j : Fin 3} (hij : i ≠ j)
    (heq : ∀ t < t₀, b i t = b j t) {ℓ : ℕ → ℝ} {X : Fin 3 → ℝ → ℝ} (hℓ : Tendsto ℓ atTop atTop) (hX : BlowLimit b t₁ ℓ X)
    {l : ℝ} (hl : 0 < l) : X i l = 0 ∧ X j l = 0 ∧ ∀ k, k ≠ i → k ≠ j → X k l = l :=
  (IsMixmaster.flow_of_expanding hb ((bianchiNine_gauge_isVacuum_iff isOpen_Iio hb).1 hV) ht₁ h1).equal_limit hij
    (fun t ht => heq t (ht.trans ht₁)) hℓ hX.pointwise hl

/-- **The attractor theorem** (Ringström's statement for vacuum Bianchi IX): if the volume grows at one time and no two scale factors are
equal, then with `nᵢ = e^(2 bᵢ)/∑ b'`

* the products `nᵢ nⱼ`, `i ≠ j`, tend to `0` as `t → −∞`;
* `∑ (bᵢ'/∑ b')² + ½ ∑ nᵢ²` tends to `1`.

The solutions of `nᵢ nⱼ = 0` are those of Bianchi types I and II: the free motion and the bounce. -/
theorem attractor {t₁ : ℝ} (ht₁ : t₁ < t₀) (h1 : 0 < ∑ i, deriv (b i) t₁)
    (hne : ∀ i j, i ≠ j → ∃ t < t₀, b i t ≠ b j t) :
    (∀ i j, i ≠ j → Tendsto (fun t => exp (2 * b i t) / (∑ k, deriv (b k) t) * (exp (2 * b j t) / ∑ k, deriv (b k) t)) atBot (𝓝 0)) ∧
    Tendsto (fun t => ∑ i, (deriv (b i) t / ∑ k, deriv (b k) t) ^ 2 +
      1 / 2 * ∑ i, (exp (2 * b i t) / ∑ k, deriv (b k) t) ^ 2) atBot (𝓝 1) := by
  have h := IsMixmaster.flow_of_expanding hb ((bianchiNine_gauge_isVacuum_iff isOpen_Iio hb).1 hV) ht₁ h1
  have hP : ∀ t, expan (fun i => deriv (b i)) t = ∑ k, deriv (b k) t := fun t => by rw [Fin.sum_univ_three, expan]
  have key : ∀ i j, i ≠ j → Tendsto (fun t => exp (2 * b i t) / (∑ k, deriv (b k) t) * (exp (2 * b j t) / ∑ k, deriv (b k) t))
      atBot (𝓝 0) := fun i j hij => by
    have h2 := Real.tendsto_exp_atBot.comp (h.attractor (fun i j hij => unequal_before hb hV ht₁ hij (hne i j hij)) hij)
    refine h2.congr' ?_
    filter_upwards [eventually_lt_atBot t₁] with t ht
    have hp := h.pos t ht
    simp only [Function.comp, pairL]
    rw [← hP, Real.exp_sub, mul_add, Real.exp_add, two_mul (log _), Real.exp_add, Real.exp_log hp]
    field_simp
  refine ⟨key, ?_⟩
  have h3 := (((key 0 1 (by decide)).add (key 1 2 (by decide))).add (key 2 0 (by decide))).const_add 1
  simp only [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_lt_atBot t₁] with t ht
  have hp := (h.pos t ht).ne'
  have h4 := h.sum_sq ht
  rw [pot, wallPot_eq] at h4
  rw [hP] at hp h4
  simp only [Fin.sum_univ_three (f := fun i => (_ : ℝ) ^ 2)]
  generalize ∑ k, deriv (b k) t = P at *
  field_simp
  linear_combination (-2 : ℝ) * h4

end

/-- **Solutions to which `approach_inside_iff` and `attractor` apply exist**: a vacuum Bianchi IX metric on `t < 0` whose volume grows at
all times and no two of whose scale factors are equal. -/
theorem exists_unequal : ∃ b : Fin 3 → ℝ → ℝ, (∀ i, ContDiffOn ℝ 2 (b i) (Iio 0)) ∧
    IsVacuum (mixmasterMetric b) (eulerSlab (Iio 0)) ∧ (∀ t < 0, 0 < ∑ i, deriv (b i) t) ∧
    ∀ i j, i ≠ j → ∃ t < 0, b i t ≠ b j t := by
  set b₀ : Fin 3 → ℝ := ![0, -1, -2] with hb₀
  set v₀ : Fin 3 → ℝ := ![1, 1, (wallPot b₀ / 2 - 1) / 2] with hv₀
  have hpot := pot_ge (fun i _ => b₀ i) 0
  have h1 : exp (4 / 3 * sumB (fun i _ => b₀ i) 0) ≤ 1 :=
    Real.exp_le_one_iff.2 (by simp [sumB, hb₀]; norm_num)
  have h2 : -(3 / 2) ≤ wallPot b₀ := by unfold pot at hpot; linarith
  obtain ⟨b, hb, hV, hpos, hlim, -⟩ := exists_vacuum (b₀ := b₀) (v₀ := v₀)
    (by rw [dewitt_eq]; simp [hv₀]; ring) (by rw [Fin.sum_univ_three]; simp [hv₀]; linarith)
  refine ⟨b, hb, hV, hpos, fun i j hij => ?_⟩
  by_contra hcon
  push Not at hcon
  have h3 : b₀ i = b₀ j := tendsto_nhds_unique (hlim i) ((hlim j).congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht using (hcon t ht).symm))
  fin_cases i <;> fin_cases j <;> simp [hb₀] at hij h3

/-- **Recollapse**, as a statement: a vacuum Bianchi IX metric on `t < t₀` cannot have a volume that never grows, that is, one that
expands without end toward `t → −∞`. -/
def Recollapse : Prop :=
  ∀ (b : Fin 3 → ℝ → ℝ) (t₀ : ℝ), (∀ i, ContDiffOn ℝ 2 (b i) (Iio t₀)) → IsVacuum (mixmasterMetric b) (eulerSlab (Iio t₀)) →
    ∃ t₁ < t₀, 0 < ∑ i, deriv (b i) t₁

/-- Under `Recollapse` every vacuum Bianchi IX metric on `t < t₀` has its singularity of zero volume at `t → −∞`, and `approach` applies to
it. -/
theorem singular_of_recollapse (hR : Recollapse) {b : Fin 3 → ℝ → ℝ} {t₀ : ℝ} (hb : ∀ i, ContDiffOn ℝ 2 (b i) (Iio t₀))
    (hV : IsVacuum (mixmasterMetric b) (eulerSlab (Iio t₀))) : Tendsto (fun t => ∑ i, b i t) atBot atBot :=
  (singular_iff_expanding hb hV).2 (hR b t₀ hb hV)

/-- **Every start inside the walls occurs.** For every point `z` of the big table and every null velocity `v₀` with `∑ v₀ = 1` there is a
sequence of vacuum Bianchi IX metrics `b n` on `t < 0`, one metric for each `n`, and of times `T n < 0`, whose scale factors, rescaled at
`T n` by lengths that tend to infinity, converge uniformly on bounded intervals to a billiard of the half-plane that starts from the point
`z` with velocity `v₀`. -/
theorem every_start {z : ℍ} (hz : z ∈ bigTable) {v₀ : Fin 3 → ℝ} (hv : dewitt v₀ = 0) (hv1 : ∑ i, v₀ i = 1) :
    ∃ (b : ℕ → Fin 3 → ℝ → ℝ) (T : ℕ → ℝ) (B : Fin 3 → ℝ → ℝ), (∀ n i, ContDiffOn ℝ 2 (b n i) (Iio 0)) ∧
      (∀ n, IsVacuum (mixmasterMetric (b n)) (eulerSlab (Iio 0))) ∧ (∀ n, T n < 0) ∧
      Tendsto (fun n => len (b n) (fun i => deriv (b n i)) (T n)) atTop atTop ∧
      (∀ i A, TendstoUniformlyOn (fun n τ => rescale (b n) (fun i => deriv (b n i)) (T n) i τ) (B i) atTop (Icc 0 A)) ∧
      IsBilliard B ∧ PlaneBilliard B ∧ planePt (fun i => B i 0) = z ∧
      ∃ ε > 0, ∀ τ ∈ Icc 0 ε, ∀ i, B i τ = B i 0 + v₀ i * τ := by
  have hpos := (mem_bigTable_iff one_pos z).1 hz
  set S := ∑ i, betaOf 1 z i with hS
  have hS0 : 0 < S := Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  have e : ∀ i, betaOf (1 / S) z i = 1 / S * betaOf 1 z i := betaOf_smul (1 / S) z
  have hsum : ∑ i, betaOf (1 / S) z i = 1 := by
    simp only [e, ← Finset.mul_sum]
    rw [← hS]; field_simp
  obtain ⟨b, T, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    realise ((mem_bigTable_iff (by positivity : 0 < 1 / S) z).1 hz) hsum hv hv1
  have h0 : (fun i => B i 0) = betaOf (1 / S) z := funext h7
  refine ⟨b, T, B, h1, h2, h3, h4, h5, h6, h6.plane h9 h10, ?_, ?_⟩
  · rw [h0]; exact planePt_betaOf (by positivity) z
  · obtain ⟨ε, hε, h⟩ := h8
    exact ⟨ε, hε, fun τ hτ i => by rw [h τ hτ i, h7 i]⟩

end RH.GravityLaw.BianchiNine
