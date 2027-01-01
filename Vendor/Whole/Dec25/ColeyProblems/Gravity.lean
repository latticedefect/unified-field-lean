import Vendor.Whole.Dec24.GravityLaw.Root.Recollapse
import Vendor.Whole.Dec24.PenroseProcess.PenroseProcess
import Vendor.Whole.Dec24.GravityLaw.Greybody.ModeStability
import Vendor.Whole.Dec24.GravityLaw.Greybody.Extremal
import Vendor.Whole.Dec24.GravityLaw.Linearised

/-!
# Coley's open problems of general relativity, against the tree's Lean

Tom, 2026-12-25, on A. A. Coley, *Open problems in mathematical physics* (arXiv:1710.02105, Phys. Scr. 92 (2017) 093003): "can we
get all the problems in lean that haven't been solved and just use the lean we have to solve them".

This file takes the problems of Coley's §3 and §5 for which the tree has the objects, states each one in the tree's language
(`RH.GravityLaw`: metrics by components on `ℝⁿ`, `IsVacuum`, `IsGeodesic`), and proves what the tree's theorems give.

* **P13, the Bianchi IX attractor.** Coley: "Prove that the past attractor of the Bianchi type IX dynamical system coincides with the
  Mixmaster attractor rather than being a subset thereof." In Hubble-normalised variables `Σᵢ = bᵢ'/∑b'`, `Nᵢ = e^{2bᵢ}/∑b'`
  (`hubbleState`), the Mixmaster attractor is the set of vacuum Bianchi I and II states (`mixmasterAttractor`), and the past attractor
  is the closure of the past limit sets of the generic solutions (`pastAttractor`; generic: vacuum Bianchi IX, no two scale factors
  equal for all times). **`ringstrom`**: `pastAttractor ⊆ mixmasterAttractor`, for every generic solution, with no hypothesis of
  expansion, because the tree also proves Lin and Wald's recollapse (`RH.GravityLaw.Root.recollapse`). So Coley's P13 is exactly the
  other inclusion (`P13`), and **`p13_iff`**: `P13 ↔ pastAttractor = mixmasterAttractor`.
* **P3 on the Kerr family.** `penrose_kerr`: for `0 ≤ a ≤ M`, `M > 0`, the area of the outer horizon satisfies
  `8πM² ≤ A ≤ 16πM²`; `penrose_kerr_eq_iff`: `A = 16πM²` exactly when `a = 0`. The upper bound is the Penrose inequality, here on
  the stationary holes only.
* **P1, the overspinning test.** Coley: "a naked singularity might possibly be produced by overspinning a black hole". `no_overspin`:
  every scalar wave scattered by the extremal hole `a = M` changes `M² − J` to first order by a non-negative amount
  (`RH.GravityLaw.Greybody.extremal_gap_nonneg`), and after the finite step `M² − J ≥ 0` (`extremal_step_nonneg`).
* **P5, the linear part.** `kerr_mode_stability`: for `0 ≤ a < M`, no mode of the scalar wave on the real axis
  (`hole_noMode_all`, Whiting's theorem by the route of Andersson, Ma, Paganini and Whiting).
* **RB21, the Newtonian limit to first order.** `newtonian_limit`: for the family `g = η − 2εU(dt² + dx²)`, Einstein's equations
  for dust at rest hold to first order in `ε` exactly when `ΔU = (κ/2)ρ`, and the acceleration of slow geodesics over `ε` tends to
  `−∇U` (`einstein_dust_iff_poisson`, `newton_acceleration`).

What is not here: P1, P2, P3, P5 as stated by Coley (weak and strong cosmic censorship, the Penrose inequality for general data,
nonlinear stability of Kerr) are statements about the maximal Cauchy development of arbitrary data, and the tree has no Lorentzian
manifold beyond one chart of `ℝⁿ`, no Cauchy development and no ADM mass. They are not stated here. (Since 2026-12-31 both forms of censorship are in
`Vendor/Whole/Dec31/VacuumCensorship/`, with OpenAI's definitions of a development: they fail, `RH.VacuumCensorship.strong_fails`, `weak_fails`.)
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColeyProblems

open Real Filter Set Topology
open RH.GravityLaw RH.GravityLaw.BianchiNine

/-! ## P13: the past attractor of Bianchi IX -/

/-- The Hubble-normalised state of a Bianchi IX solution at time `t`: `Σᵢ = bᵢ'/∑ b'` and `Nᵢ = e^{2 bᵢ}/∑ b'`. -/
def hubbleState (b : Fin 3 → ℝ → ℝ) (t : ℝ) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (fun i => deriv (b i) t / ∑ k, deriv (b k) t, fun i => exp (2 * b i t) / ∑ k, deriv (b k) t)

/-- **The Mixmaster attractor**: the states of vacuum Bianchi types I and II, `∑ Σ = 1`, `Nᵢ ≥ 0`, at most one `Nᵢ ≠ 0`, and the
constraint `∑ Σᵢ² + ½ ∑ Nᵢ² = 1`. With all `Nᵢ = 0` it is the Kasner circle; with one `Nᵢ > 0` the orbits of Taub's Bianchi II
solutions. -/
def mixmasterAttractor : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {y | ∑ i, y.1 i = 1 ∧ (∀ i, 0 ≤ y.2 i) ∧ (∀ i j, i ≠ j → y.2 i * y.2 j = 0) ∧
    ∑ i, y.1 i ^ 2 + 1 / 2 * ∑ i, y.2 i ^ 2 = 1}

/-- The past limit set of a solution: the cluster points of its state as `t → −∞`. -/
def pastLimitSet (b : Fin 3 → ℝ → ℝ) : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {y | MapClusterPt y atBot (hubbleState b)}

/-- **A generic vacuum Bianchi IX solution**: `C²` on `t < t₀`, vacuum in the gauge of the tree's mixmaster metric, and no two scale
factors equal at all times (the solutions with two equal ones are the locally rotationally symmetric ones, Taub's family). -/
def IsGenericIX (b : Fin 3 → ℝ → ℝ) : Prop :=
  ∃ t₀ : ℝ, (∀ i, ContDiffOn ℝ 2 (b i) (Iio t₀)) ∧ IsVacuum (mixmasterMetric b) (eulerSlab (Iio t₀)) ∧
    ∀ i j, i ≠ j → ∃ t < t₀, b i t ≠ b j t

/-- **The past attractor of Bianchi IX**: the closure of the past limit sets of all generic solutions. -/
def pastAttractor : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  closure (⋃ b ∈ {b | IsGenericIX b}, pastLimitSet b)

/-- **Coley's P13**, the half that is open: every state of the Mixmaster attractor is in the past attractor. -/
def P13 : Prop := mixmasterAttractor ⊆ pastAttractor

theorem isClosed_mixmasterAttractor : IsClosed mixmasterAttractor := by
  have c1 : ∀ i : Fin 3, Continuous fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) => y.1 i := fun i =>
    (continuous_apply i).comp continuous_fst
  have c2 : ∀ i : Fin 3, Continuous fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) => y.2 i := fun i =>
    (continuous_apply i).comp continuous_snd
  have hs : IsClosed {y : (Fin 3 → ℝ) × (Fin 3 → ℝ) | ∑ i, y.1 i = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => c1 i) continuous_const
  have hn : IsClosed {y : (Fin 3 → ℝ) × (Fin 3 → ℝ) | ∀ i, 0 ≤ y.2 i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (c2 i)
  have hp : IsClosed {y : (Fin 3 → ℝ) × (Fin 3 → ℝ) | ∀ i j, i ≠ j → y.2 i * y.2 j = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq ((c2 i).mul (c2 j)) continuous_const
  have hc : IsClosed {y : (Fin 3 → ℝ) × (Fin 3 → ℝ) | ∑ i, y.1 i ^ 2 + 1 / 2 * ∑ i, y.2 i ^ 2 = 1} :=
    isClosed_eq ((continuous_finsetSum _ fun i _ => (c1 i).pow 2).add
      (continuous_const.mul (continuous_finsetSum _ fun i _ => (c2 i).pow 2))) continuous_const
  exact hs.inter (hn.inter (hp.inter hc))

/-- A cluster point of `f` along `l` lies in every closed set that `f` is eventually in. -/
theorem mem_of_mapClusterPt {X Y : Type*} [TopologicalSpace Y] {l : Filter X} {f : X → Y} {y : Y}
    {C : Set Y} (hy : MapClusterPt y l f) (hC : IsClosed C) (hf : ∀ᶠ x in l, f x ∈ C) : y ∈ C :=
  hC.closure_subset (ClusterPt.mem_closure_of_mem hy C hf)

/-- A cluster point of `f` along `l` is sent by a continuous `φ` to the limit of `φ ∘ f`. -/
theorem eq_of_mapClusterPt {X Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z] {l : Filter X}
    {f : X → Y} {y : Y} {φ : Y → Z} {c : Z} (hy : MapClusterPt y l f) (hφ : Continuous φ)
    (h : Tendsto (φ ∘ f) l (𝓝 c)) : φ y = c := by
  have h1 : MapClusterPt (φ y) l (φ ∘ f) := MapClusterPt.continuousAt_comp hφ.continuousAt hy
  exact eq_of_nhds_neBot (ClusterPt.mono h1 h)

/-- **Ringström's attractor theorem, for every generic solution**: the past limit set of a generic vacuum Bianchi IX solution lies in
the Mixmaster attractor. No hypothesis of expansion: the tree's recollapse theorem supplies a time at which the volume grows. -/
theorem pastLimitSet_subset {b : Fin 3 → ℝ → ℝ} (hb : IsGenericIX b) : pastLimitSet b ⊆ mixmasterAttractor := by
  obtain ⟨t₀, hC, hV, hne⟩ := hb
  obtain ⟨t₁, ht₁, h1⟩ := RH.GravityLaw.Root.recollapse b t₀ hC hV
  obtain ⟨hprod, hcon⟩ := attractor hC hV ht₁ h1 hne
  have hflow := IsMixmaster.flow_of_expanding hC ((bianchiNine_gauge_isVacuum_iff isOpen_Iio hC).1 hV) ht₁ h1
  have hpos : ∀ᶠ t in atBot, 0 < ∑ k, deriv (b k) t := by
    filter_upwards [eventually_lt_atBot t₁] with t ht
    have := hflow.pos t ht
    rwa [expan, ← Fin.sum_univ_three (f := fun i => deriv (b i) t)] at this
  intro y hy
  have c1 : ∀ i : Fin 3, Continuous fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) => y.1 i := fun i =>
    (continuous_apply i).comp continuous_fst
  have c2 : ∀ i : Fin 3, Continuous fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) => y.2 i := fun i =>
    (continuous_apply i).comp continuous_snd
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine eq_of_mapClusterPt hy (φ := fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) => ∑ i, y.1 i)
      (continuous_finsetSum _ fun i _ => c1 i) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hpos] with t ht
    simp only [Function.comp, hubbleState, ← Finset.sum_div]
    exact (div_self ht.ne').symm
  · intro i
    refine mem_of_mapClusterPt hy (C := {y : (Fin 3 → ℝ) × (Fin 3 → ℝ) | 0 ≤ y.2 i})
      (isClosed_le (f := fun _ : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (0 : ℝ)) continuous_const (c2 i)) ?_
    filter_upwards [hpos] with t ht
    exact div_nonneg (exp_pos _).le ht.le
  · intro i j hij
    exact eq_of_mapClusterPt hy (φ := fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) => y.2 i * y.2 j) ((c2 i).mul (c2 j))
      (hprod i j hij)
  · exact eq_of_mapClusterPt hy (φ := fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) => ∑ i, y.1 i ^ 2 + 1 / 2 * ∑ i, y.2 i ^ 2)
      ((continuous_finsetSum _ fun i _ => (c1 i).pow 2).add
        (continuous_const.mul (continuous_finsetSum _ fun i _ => (c2 i).pow 2))) hcon

/-- **The proved half of P13**: the past attractor of Bianchi IX lies in the Mixmaster attractor. -/
theorem ringstrom : pastAttractor ⊆ mixmasterAttractor :=
  closure_minimal (iUnion₂_subset fun _ hb => pastLimitSet_subset hb) isClosed_mixmasterAttractor

/-- **Coley's P13 is the equality**: with Ringström's half proved, the open statement `P13` holds exactly when the past attractor is
the Mixmaster attractor. -/
theorem p13_iff : P13 ↔ pastAttractor = mixmasterAttractor :=
  ⟨fun h => ringstrom.antisymm h, fun h => h.ge⟩

/-! ## P3 on the Kerr family -/

open RH.FabricEntropy (area angMom) in
/-- **The Penrose inequality and the extremality bound on the Kerr family**: `8πM² ≤ A ≤ 16πM²` for `0 ≤ a ≤ M`, `M > 0`, with `A`
the area of the outer horizon. -/
theorem penrose_kerr {M a : ℝ} (ha : 0 ≤ a) (h : a ≤ M) (hM : 0 < M) :
    8 * π * M ^ 2 ≤ area M a ∧ area M a ≤ 16 * π * M ^ 2 := by
  have e : area M a = 16 * π * M ^ 2 * RH.PenroseProcess.irrShare M a := by
    rw [RH.PenroseProcess.irrShare, RH.PenroseProcess.irrSq]
    field_simp
  have h1 := RH.PenroseProcess.half_le_irrShare ha h hM
  have h2 := RH.PenroseProcess.irrShare_le_one ha h hM
  have hp : 0 < 16 * π * M ^ 2 := by positivity
  rw [e]
  constructor <;> nlinarith

open RH.FabricEntropy (area) in
/-- **Equality in the Penrose inequality on the Kerr family exactly at Schwarzschild**: `A = 16πM²` iff `a = 0`. -/
theorem penrose_kerr_eq_iff {M a : ℝ} (ha : 0 ≤ a) (h : a ≤ M) (hM : 0 < M) :
    area M a = 16 * π * M ^ 2 ↔ a = 0 := by
  have e : area M a = 16 * π * M ^ 2 * RH.PenroseProcess.irrShare M a := by
    rw [RH.PenroseProcess.irrShare, RH.PenroseProcess.irrSq]
    field_simp
  have hp : (16 * π * M ^ 2) ≠ 0 := by positivity
  rw [e, RH.PenroseProcess.irrShare_eq_D ha h hM]
  constructor
  · intro hE
    have h1 : (1 + RH.KerrComplexTime.D M a / M) / 2 = 1 := by
      have := mul_left_cancel₀ hp (hE.trans (mul_one _).symm)
      exact this
    have h2 : RH.KerrComplexTime.D M a = M := by
      field_simp at h1
      linarith
    have h3 : M ^ 2 - a ^ 2 = M ^ 2 := by
      have hD : 0 ≤ M ^ 2 - a ^ 2 := by nlinarith
      have := Real.sq_sqrt hD
      rw [← this]
      unfold RH.KerrComplexTime.D at h2
      rw [h2]
    nlinarith
  · rintro rfl
    have : RH.KerrComplexTime.D M 0 = M := by
      unfold RH.KerrComplexTime.D
      simp [Real.sqrt_sq hM.le]
    rw [this, div_self hM.ne']
    norm_num

/-! ## P1: the extremal hole is not overspun by a scattered wave -/

open RH.GravityLaw.Greybody in
/-- **No overspinning of the extremal Kerr hole** (Wald's test of weak cosmic censorship, for the scalar wave): for every scattering
solution of the extremal hole `a = M`, `M > 0`, `ω ≠ 0`, the change of `M² − J` to first order is `≥ 0`, and after the hole has taken
what the wave gives it, `M² − J ≥ 0`. -/
theorem no_overspin {M om m lam : ℝ} {R T : ℂ} {u u' : ℝ → ℂ} (hM : 0 < M) (hom : om ≠ 0)
    (hs : IsExtremalScattering M om m lam R T u u') :
    0 ≤ fderiv ℝ gapMJ (M, RH.FabricEntropy.angMom M M) (absorbed om m R) ∧
      0 ≤ gapMJ ((M, RH.FabricEntropy.angMom M M) + absorbed om m R) :=
  ⟨extremal_gap_nonneg hM hom hs, extremal_step_nonneg hM hom hs⟩

/-! ## P5: mode stability of Kerr -/

open RH.GravityLaw.Greybody in
/-- **Mode stability of the Kerr hole on the real axis, for the scalar wave**: for `0 ≤ a < M`, `ω ≠ 0`, `ω ≠ mΩ₊` and every `m`, `λ`,
a solution of the radial equation that is ingoing at the horizon and outgoing at infinity has zero amplitude. -/
theorem kerr_mode_stability {M a om m : ℝ} (ha : 0 ≤ a) (h : a < M) (hom : om ≠ 0)
    (hq : om - m * RH.KerrComplexTime.omp M a ≠ 0) (lam : ℝ) :
    NoMode (Qx M a om m lam) om (om - m * RH.KerrComplexTime.omp M a) :=
  hole_noMode_all ha h hom hq lam

/-! ## RB21: the Newtonian limit to first order -/

open RH.GravityLaw.Linearised in
/-- **The Newtonian limit to first order** (Bartnik's RB21 at first order in `ε`): for the family `g_ε = η − 2εU(dt² + dx²)`,
Einstein's equations `G = κT` for dust at rest hold to first order exactly when `ΔU = (κ/2)ρ`; and for slow curves that are geodesics
of `g_ε` at `t`, the acceleration over `ε` tends to `−∇U`. -/
theorem newtonian_limit {U : Coord 3 → ℝ} {p : Coord 4} (hU : ContDiffAt ℝ 2 U (space p)) (ρ : Coord 3 → ℝ) (κ : ℝ) :
    ((∀ a b, HasDerivAt (fun ε => einsteinTensor (newtonMetric U ε) a b p - κ * dust U ρ ε p a b) 0 0) ↔
      laplacian U (space p) = κ / 2 * ρ (space p)) ∧
    ∀ {γ : ℝ → ℝ → Coord 4} {t : ℝ},
      (∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ k, Covariance.geodesicResidual (newtonMetric U ε) (γ ε) t k = 0) →
      Tendsto (fun ε => γ ε t) (𝓝[≠] 0) (𝓝 p) →
      (∀ i, Tendsto (fun ε => deriv (fun s => γ ε s i) t) (𝓝[≠] 0) (𝓝 (atRest i))) → ∀ i : Fin 3,
      Tendsto (fun ε => deriv (fun u => deriv (fun s => γ ε s i.succ) u) t / ε) (𝓝[≠] 0)
        (𝓝 (-coordPartial i U (space p))) :=
  ⟨einstein_dust_iff_poisson hU ρ κ, fun hγ hx hv i => newton_acceleration hU hγ hx hv i⟩

end RH.ColeyProblems
