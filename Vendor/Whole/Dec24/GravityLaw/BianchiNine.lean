import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Su2
import Vendor.Whole.Dec24.GravityLaw.BianchiNine.HalfPlane
import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Realise

/-!
# The table of the billiard from Einstein's equations: vacuum Bianchi IX

The files of `BianchiNine/`: `Frame` (curvature in a moving frame), `Metric`, `Su2` (the metric and its forms), `Vacuum` (the field
equations), `Walls` (the table), `Flow`, `Decay` (estimates toward the singularity), `SharpWall`, `Limit`, `Billiard` (limits of rescaled
solutions), `Approach`, `Existence`, `Realise`, `HalfPlane`.

* `table_of_bianchiNine`: the walls of the potential, the reflections and the relabellings of the axes give the record's group `W` and
  tile.
* `PlaneBilliard`: a billiard inside the cone, seen in the half-plane: geodesics of `(dx² + dy²)/y²` between the walls, reflected by
  `wallRefl i` at the `i`-th.
* `approach`: along every sequence of times tending to the singularity, a subsequence of a vacuum Bianchi IX solution, seen from these times
  in its own units, converges to a billiard; if the limit starts inside the cone it is a `PlaneBilliard`, and the points of the half-plane
  converge.
* `every_start`: every point inside the walls and every direction is the start of such a limit of vacuum solutions.

On the proof path: the record's billiard, on which its waves live, is the limit of Einstein's equations at a singularity.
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

/-- **Vacuum Bianchi IX follows the billiard of its walls toward the singularity.** Let `b` be of class `C²` on `t < t₀`, let the Bianchi IX
metric in the gauge `N = e^(∑ b)` solve Einstein's vacuum equations there, and let its volume grow at one time. Seen from a time `T`, in the
units `P = ∑ b'(T)` and `len = ∑ (−bᵢ(T) + ½ log P)`, its scale factors are `rescale b b' T i τ`, `τ ≥ 0` toward the singularity. Then

* the unit of length tends to infinity as `t → −∞`;
* along every sequence `T n → −∞` there is a subsequence for which they converge, uniformly on bounded intervals, to a billiard `B` with
  `∑ B(0) = 1`: straight lines with null velocity where all `Bᵢ > 0`, the reflection of the DeWitt form at the wall `Bᵢ = 0`;
* if `B(0)` is inside the cone of the DeWitt form, `B` is a billiard of the half-plane, with its geodesics and reflections, and the points
  of the half-plane converge to its points at every `τ`. -/
theorem approach {b : Fin 3 → ℝ → ℝ} {t₀ t₁ : ℝ} (hb : ∀ i, ContDiffOn ℝ 2 (b i) (Iio t₀))
    (hV : IsVacuum (mixmasterMetric b) (eulerSlab (Iio t₀))) (ht₁ : t₁ < t₀) (h1 : 0 < ∑ i, deriv (b i) t₁) :
    Tendsto (len b fun i => deriv (b i)) atBot atTop ∧
    ∀ T : ℕ → ℝ, Tendsto T atTop atBot → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ B : Fin 3 → ℝ → ℝ,
      (∀ i A, TendstoUniformlyOn (fun n τ => rescale b (fun i => deriv (b i)) (T (φ n)) i τ) (B i) atTop (Icc 0 A)) ∧
      IsBilliard B ∧ B 0 0 + B 1 0 + B 2 0 = 1 ∧
      (dewitt (fun i => B i 0) < 0 → PlaneBilliard B ∧ ∀ τ, 0 ≤ τ →
        Tendsto (fun n => planePt fun i => rescale b (fun i => deriv (b i)) (T (φ n)) i τ) atTop
          (𝓝 (planePt fun i => B i τ))) := by
  have hflow := IsMixmaster.flow_of_expanding hb ((bianchiNine_gauge_isVacuum_iff isOpen_Iio hb).1 hV) ht₁ h1
  refine ⟨hflow.len_tendsto, fun T hT => ?_⟩
  obtain ⟨φ, hφ, B, hBu, hB, hB1, hmono, hspeed⟩ := flow_approach hflow hT
  refine ⟨φ, hφ, B, hBu, hB, hB1, fun hin => ?_⟩
  have hin' : ∀ τ, 0 ≤ τ → dewitt (fun i => B i τ) < 0 := fun τ hτ => (hmono 0 τ le_rfl hτ).trans_lt hin
  refine ⟨hB.plane hin' (hspeed hin), fun τ hτ => tendsto_planePt (hB.mem_nappe hτ (hin' τ hτ)) ?_⟩
  exact tendsto_pi_nhds.2 fun i => (hBu i τ).tendsto_at ⟨hτ, le_rfl⟩

/-- **Every start inside the walls occurs.** For every point `z` of the big table and every null velocity `v₀` with `∑ v₀ = 1` there are vacuum
Bianchi IX metrics whose rescaled scale factors converge, uniformly on bounded intervals, to a billiard of the half-plane that starts from
the point `z` with velocity `v₀`. -/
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
