import Vendor.Whole.Dec22.YangMillsTheta.HeckeLimit
import Vendor.Whole.Dec18.SethWilsonNotes.BrandtLoops

/-!
# The Hecke-edge torus: above the Wilson torus, with the same continuum limit

`RH.WilsonHecke.heckeEdge k η = (k + 1)/B_k(η)` is the Hecke ratio at the Ramanujan edge, `a_k(2√q)/a_k(q + 1)` at
`η = ½ log q`, with `B_k(η) = ∑_{j ≤ k} cosh((k − 2j)η)` the boost character.

* `edgeWeights η`: these ratios are ym_gap's 2D torus weights (`YangMills.TorusTwoD.Weights`) with `q = sech η`.
* `wilson_le_edge`, `wilson_Z_le_edge`: at a coupling matched at spin ½ (`r1 β = sech η`), every Wilson weight is at most
  the edge weight, so the Wilson torus is below the edge torus at every area.
* `lattice_le_edge`, `heckeSquare_le_edge`: the SU(2) lattice torus at the Hecke-matched coupling is below the edge torus.
* `cusp_Z_le_edge`: the torus of any Ramanujan eigenvalue, `∑_k (|a_k(λ)|/a_k(q + 1))^A`, is below the edge torus.
* `tendsto_one_sub_heckeEdge`: `(1 − H_k(η))/η² → k(k + 2)/6` as `η → 0`, from `∑_{j ≤ k} (k − 2j)² = k(k + 1)(k + 2)/3`.
* `tendsto_edge_torus`: the edge torus with `A` plaquettes converges to `ymTorus t` when `η → 0⁺` and `A η²/6 → t`;
  `tendsto_edge_torus_hecke` in the degree, `q → 1⁺`; `hecke_edge_squeeze`: the Hecke-matched lattice torus and the edge
  torus above it have the one limit `ymTorus t`.

Why it is here: the Ramanujan edge of the Brandt and Hecke side (`RH.BrandtLoops.cusp_over_vacuum`,
`RH.WilsonEdgeODE.wilson_sandwich`) and the 2D lattice gauge theory meet at `ymTorus`, whose area transform is
`Γ(s) ζ(2s)`; the edge is an upper torus over the Wilson one with the same continuum limit.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TorusContinuum

open Real Filter Topology YangMills.TorusTwoD RH.BoostRotation RH.ClassGaugeBridge RH.WilsonHecke
  RH.WilsonEdgeODE RH.WilsonBessel RH.WilsonTorus RH.YangMillsTheta

/-! ## The edge weights -/

theorem heckeEdge_zero (η : ℝ) : heckeEdge 0 η = 1 := by simp [heckeEdge, boostChar_zero]

theorem heckeEdge_one (η : ℝ) : heckeEdge 1 η = 1 / cosh η := by
  have := (cosh_pos η).ne'
  unfold heckeEdge
  rw [boostChar_one]
  field_simp
  norm_num

theorem sech_le_one (η : ℝ) : 1 / cosh η ≤ 1 := (div_le_one (cosh_pos η)).2 (one_le_cosh η)

theorem sech_lt_one {η : ℝ} (hη : 0 < η) : 1 / cosh η < 1 :=
  (div_lt_one (cosh_pos η)).2 (one_lt_cosh.2 hη.ne')

/-- **The Hecke-edge torus**: ym_gap's 2D torus weights `a_k = H_k(η)`, `q = sech η`. -/
def edgeWeights (η : ℝ) (hη : 0 < η) : Weights where
  a k := heckeEdge k η
  a_zero := heckeEdge_zero η
  nonneg k := (heckeEdge_pos k η).le
  q := 1 / cosh η
  q_lt_one := sech_lt_one hη
  le_q j := (heckeEdge_le_sech_pow hη (j + 1)).trans
    (pow_le_of_le_one (one_div_pos.2 (cosh_pos η)).le (sech_le_one η) (by omega))
  summable := Summable.of_nonneg_of_le (fun k => (heckeEdge_pos k η).le) (heckeEdge_le_sech_pow hη)
    (summable_geometric_of_lt_one (one_div_pos.2 (cosh_pos η)).le (sech_lt_one hη))

theorem edgeWeights_Z (η : ℝ) (hη : 0 < η) (A : ℕ) : (edgeWeights η hη).Z A = ∑' k, heckeEdge k η ^ A := rfl

/-! ## The Wilson torus and the lattice torus are below it -/

/-- **Every Wilson weight is below the edge weight** at a coupling matched at spin ½: `W_k(β) ≤ H_k(η)`. -/
theorem wilson_le_edge {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) (hr : r1 β = 1 / cosh η) (k : ℕ) :
    decayRatio k β ≤ heckeEdge k η := by
  rcases Nat.lt_or_ge k 2 with h | h
  · interval_cases k
    · rw [decayRatio_zero_eq hβ, heckeEdge_zero]
    · rw [heckeEdge_one]
      exact hr.le
  · exact (wilson_sandwich hβ hη hr h).2.1.le

/-- **The Wilson torus is below the edge torus** at every area. -/
theorem wilson_Z_le_edge {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) (hr : r1 β = 1 / cosh η) {A : ℕ} (hA : 1 ≤ A) :
    (wilsonWeights β hβ).Z A ≤ (edgeWeights η hη).Z A :=
  ((wilsonWeights β hβ).summable_pow hA).tsum_le_tsum
    (fun k => pow_le_pow_left₀ (decayRatio_pos k hβ).le (wilson_le_edge hβ hη hr k) A)
    ((edgeWeights η hη).summable_pow hA)

theorem r1_matched_half {q : ℝ} (hq : 1 < q) : r1 (matchedCoupling q / 2) = 1 / cosh (rapidity q) := by
  rw [show matchedCoupling q / 2 = couplingStar q by unfold matchedCoupling; ring]
  exact (couplingStar_spec hq).2

/-- **The Hecke-matched lattice torus is below the edge torus**: the `(m + 1) × (n + 1)` SU(2) lattice torus on product
Haar measure at the coupling matched to degree `q` is at most the edge torus at `η = ½ log q`. -/
theorem lattice_le_edge {q : ℝ} (hq : 1 < q) (m n : ℕ) :
    YMCentre.Toy2D.torusZ m n (matchedCoupling q) 0 / YMCentre.Toy2D.Zβ (matchedCoupling q) ^ ((m + 1) * (n + 1)) ≤
      (edgeWeights (rapidity q) (rapidity_pos hq)).Z ((m + 1) * (n + 1)) := by
  have hb := matchedCoupling_pos hq
  rw [RH.MigdalJoin.migdal_torus hb m n]
  exact wilson_Z_le_edge (half_pos hb) (rapidity_pos hq) (r1_matched_half hq) (Nat.one_le_iff_ne_zero.2 (by positivity))

theorem heckeSquare_le_edge {q : ℝ} (hq : 1 < q) (N : ℕ) :
    heckeSquare q N ≤ (edgeWeights (rapidity q) (rapidity_pos hq)).Z ((N + 1) * (N + 1)) :=
  lattice_le_edge hq N N

/-- **Every Ramanujan eigenvalue gives a torus below the edge torus**: for `|λ| ≤ 2√q`,
`∑_k (|a_k(λ)|/a_k(q + 1))^A ≤ (edgeWeights (½ log q)).Z A`. -/
theorem cusp_Z_le_edge {q lam : ℝ} (hq : 1 < q) (hlam : |lam| ≤ 2 * √q) {A : ℕ} (hA : 1 ≤ A) :
    ∑' k, (|RH.GapSurvival.heckeSeq q lam k| / RH.GapSurvival.heckeSeq q (q + 1) k) ^ A ≤
      (edgeWeights (rapidity q) (rapidity_pos hq)).Z A := by
  have hq0 : 0 < q := by linarith
  have h0 : ∀ k, 0 ≤ (|RH.GapSurvival.heckeSeq q lam k| / RH.GapSurvival.heckeSeq q (q + 1) k) ^ A := fun k =>
    pow_nonneg (div_nonneg (abs_nonneg _) (RH.BrandtLoops.heckeSeq_vacuum_pos hq0 k).le) A
  have hle : ∀ k, (|RH.GapSurvival.heckeSeq q lam k| / RH.GapSurvival.heckeSeq q (q + 1) k) ^ A ≤
      heckeEdge k (rapidity q) ^ A := fun k =>
    pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (RH.BrandtLoops.heckeSeq_vacuum_pos hq0 k).le)
      (RH.BrandtLoops.cusp_over_vacuum hq0 hlam k) A
  have hs := (edgeWeights (rapidity q) (rapidity_pos hq)).summable_pow hA
  exact (Summable.of_nonneg_of_le h0 hle hs).tsum_le_tsum hle hs

/-! ## The edge at small rapidity -/

theorem tendsto_cosh_sub_one : Tendsto (fun u : ℝ => (cosh u - 1) / u ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hc : Tendsto (fun u : ℝ => cosh u) (𝓝[≠] 0) (𝓝 1) := by
    have := continuous_cosh.tendsto 0
    rw [cosh_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h := hc.mul tendsto_one_sub_sech
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have := (cosh_pos u).ne'
  field_simp

/-- `(cosh(cη) − 1)/η² → c²/2` as `η → 0`. -/
theorem tendsto_cosh_mul_sub_one (c : ℝ) :
    Tendsto (fun η : ℝ => (cosh (c * η) - 1) / η ^ 2) (𝓝[≠] 0) (𝓝 (c ^ 2 / 2)) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hu : Tendsto (fun η : ℝ => c * η) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun η : ℝ => c * η) (𝓝 0) (𝓝 (c * 0)) := (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with η hη
        exact mul_ne_zero hc hη
    have h := (tendsto_cosh_sub_one.comp hu).const_mul (c ^ 2)
    rw [show c ^ 2 * (1 / 2) = c ^ 2 / 2 by ring] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη' : η ≠ 0 := hη
    simp only [Function.comp]
    field_simp

/-- `∑_{j < n} (x − 2j)² = n x² − 2x n(n − 1) + (2/3) n(n − 1)(2n − 1)`. -/
theorem sum_sq_sub_two_mul (x : ℝ) : ∀ n : ℕ, ∑ j ∈ Finset.range n, (x - 2 * j) ^ 2 =
    n * x ^ 2 - 2 * x * (n * (n - 1)) + 2 * (n * (n - 1) * (2 * n - 1)) / 3
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_sq_sub_two_mul x n]
    push_cast
    ring

theorem boostChar_sub (k : ℕ) (η : ℝ) :
    boostChar k η - ((k : ℝ) + 1) = ∑ j ∈ Finset.range (k + 1), (cosh (((k : ℝ) - 2 * j) * η) - 1) := by
  unfold boostChar
  rw [Finset.sum_sub_distrib]
  simp

theorem continuous_boostChar (k : ℕ) : Continuous (boostChar k) := by
  unfold boostChar
  fun_prop

theorem boostChar_at_zero (k : ℕ) : boostChar k 0 = (k : ℝ) + 1 := by
  unfold boostChar
  simp

/-- `(B_k(η) − (k + 1))/η² → k(k + 1)(k + 2)/6`. -/
theorem tendsto_boostChar_sub (k : ℕ) :
    Tendsto (fun η => (boostChar k η - ((k : ℝ) + 1)) / η ^ 2) (𝓝[≠] 0) (𝓝 ((k : ℝ) * (k + 1) * (k + 2) / 6)) := by
  have h := tendsto_finsetSum (Finset.range (k + 1)) fun j (_ : j ∈ Finset.range (k + 1)) =>
    tendsto_cosh_mul_sub_one ((k : ℝ) - 2 * j)
  have e : ∑ j ∈ Finset.range (k + 1), ((k : ℝ) - 2 * j) ^ 2 / 2 = (k : ℝ) * (k + 1) * (k + 2) / 6 := by
    rw [← Finset.sum_div, sum_sq_sub_two_mul]
    push_cast
    ring
  rw [e] at h
  refine h.congr fun η => ?_
  rw [boostChar_sub, Finset.sum_div]

/-- **The rate of the edge weight is the Casimir over six**: `(1 − H_k(η))/η² → k(k + 2)/6` as `η → 0`. -/
theorem tendsto_one_sub_heckeEdge' (k : ℕ) :
    Tendsto (fun η => (1 - heckeEdge k η) / η ^ 2) (𝓝[≠] 0) (𝓝 ((k : ℝ) * (k + 2) / 6)) := by
  have h2 : Tendsto (fun η => boostChar k η) (𝓝[≠] 0) (𝓝 ((k : ℝ) + 1)) := by
    have := (continuous_boostChar k).tendsto 0
    rw [boostChar_at_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h := (tendsto_boostChar_sub k).div h2 hk
  rw [show (k : ℝ) * (k + 1) * (k + 2) / 6 / (k + 1) = (k : ℝ) * (k + 2) / 6 by field_simp] at h
  refine h.congr fun η => ?_
  have hB := (boostChar_pos k η).ne'
  show (boostChar k η - ((k : ℝ) + 1)) / η ^ 2 / boostChar k η = (1 - heckeEdge k η) / η ^ 2
  unfold heckeEdge
  field_simp

/-- The same as `η → 0⁺`. -/
theorem tendsto_one_sub_heckeEdge (k : ℕ) :
    Tendsto (fun η => (1 - heckeEdge k η) / η ^ 2) (𝓝[>] 0) (𝓝 ((k : ℝ) * (k + 2) / 6)) :=
  (tendsto_one_sub_heckeEdge' k).mono_left (nhdsWithin_mono _ fun _ (hx : (0 : ℝ) < _) => hx.ne')

/-- `f^A → e^L` when `f → 1`, `f > 0` and `A (f − 1) → L`. -/
theorem tendsto_pow_of_rate {ι : Type*} {l : Filter ι} {f : ι → ℝ} {A : ι → ℕ} {L : ℝ}
    (hpos : ∀ᶠ i in l, 0 < f i) (h1 : Tendsto f l (𝓝 1))
    (hA : Tendsto (fun i => (A i : ℝ) * (f i - 1)) l (𝓝 L)) :
    Tendsto (fun i => f i ^ A i) l (𝓝 (exp L)) := by
  have hl : Tendsto (fun i => (A i : ℝ) * (f i - 1) / f i) l (𝓝 L) := by
    have h := hA.div h1 one_ne_zero
    rwa [div_one] at h
  have hlog : Tendsto (fun i => (A i : ℝ) * log (f i)) l (𝓝 L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hA ?_ ?_
    · filter_upwards [hpos] with i hi
      have h := one_sub_inv_le_log_of_pos hi
      have hne := hi.ne'
      have e : (A i : ℝ) * (f i - 1) / f i = (A i : ℝ) * (1 - (f i)⁻¹) := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    · filter_upwards [hpos] with i hi
      exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hi) (Nat.cast_nonneg _)
  refine ((continuous_exp.tendsto _).comp hlog).congr' ?_
  filter_upwards [hpos] with i hi
  simp only [Function.comp]
  rw [← log_pow, exp_log (pow_pos hi _)]

/-- **Each edge weight, raised to the area, converges to the heat-kernel weight of its Casimir**:
`H_k(η)^A → e^{−k(k+2)t}` when `η → 0` and `A η²/6 → t`. -/
theorem tendsto_heckeEdge_pow {ι : Type*} {l : Filter ι} {η : ι → ℝ} {A : ι → ℕ} {t : ℝ}
    (hη : Tendsto η l (𝓝[≠] 0)) (hA : Tendsto (fun i => (A i : ℝ) * η i ^ 2 / 6) l (𝓝 t)) (k : ℕ) :
    Tendsto (fun i => heckeEdge k (η i) ^ A i) l (𝓝 (exp (-((k : ℝ) * (k + 2)) * t))) := by
  have hr := (tendsto_one_sub_heckeEdge' k).comp hη
  have hne : ∀ᶠ i in l, η i ≠ 0 := hη.eventually self_mem_nhdsWithin
  have h0 : Tendsto (fun i => η i ^ 2) l (𝓝 0) := by
    have := (hη.mono_right nhdsWithin_le_nhds).pow 2
    simpa using this
  have h1 : Tendsto (fun i => heckeEdge k (η i)) l (𝓝 1) := by
    have h := (h0.mul hr).const_sub 1
    rw [zero_mul, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hne] with i hi
    simp only [Function.comp]
    field_simp
    ring
  refine tendsto_pow_of_rate (Eventually.of_forall fun i => heckeEdge_pos k (η i)) h1 ?_
  have h := (hA.mul hr).const_mul (-6)
  rw [show -6 * (t * ((k : ℝ) * (k + 2) / 6)) = -((k : ℝ) * (k + 2)) * t by ring] at h
  refine h.congr' ?_
  filter_upwards [hne] with i hi
  simp only [Function.comp]
  field_simp
  ring

/-- **The edge torus converges to the continuum torus** when `η → 0` (`η ≠ 0`) and `A η²/6 → t > 0`. -/
theorem tendsto_edge_torus' {ι : Type*} {l : Filter ι} {η : ι → ℝ} (hη0 : ∀ i, 0 < η i) {A : ι → ℕ} {t : ℝ}
    (ht : 0 < t) (hη : Tendsto η l (𝓝[≠] 0)) (hA : Tendsto (fun i => (A i : ℝ) * η i ^ 2 / 6) l (𝓝 t)) :
    Tendsto (fun i => (edgeWeights (η i) (hη0 i)).Z (A i)) l (𝓝 (ymTorus t)) := by
  show Tendsto (fun i => ∑' k, heckeEdge k (η i) ^ A i) l (𝓝 (∑' k : ℕ, exp (-((k : ℝ) * (k + 2)) * t)))
  have hq1 : exp (-t) < 1 := by rw [exp_lt_one_iff]; linarith
  refine tendsto_tsum_of_dominated_convergence (bound := fun k => exp (-t) ^ k)
    (summable_geometric_of_lt_one (exp_pos _).le hq1) (fun k => tendsto_heckeEdge_pow hη hA k) ?_
  have h1 := tendsto_heckeEdge_pow hη hA 1
  have hlt : exp (-(((1 : ℕ) : ℝ) * ((1 : ℕ) + 2)) * t) < exp (-t) := by
    rw [exp_lt_exp]; push_cast; linarith
  filter_upwards [h1.eventually_lt_const hlt] with i hi k
  have hw := (heckeEdge_pos k (η i)).le
  rw [norm_eq_abs, abs_of_nonneg (pow_nonneg hw _)]
  calc heckeEdge k (η i) ^ A i ≤ ((1 / cosh (η i)) ^ k) ^ A i :=
        pow_le_pow_left₀ hw (heckeEdge_le_sech_pow (hη0 i) k) _
    _ = (heckeEdge 1 (η i) ^ A i) ^ k := by rw [heckeEdge_one, ← pow_mul, ← pow_mul, mul_comm]
    _ ≤ exp (-t) ^ k := pow_le_pow_left₀ (pow_nonneg (heckeEdge_pos 1 _).le _) hi.le _

/-- **The edge torus converges to the continuum torus** when `η → 0⁺` and `A η²/6 → t > 0`. -/
theorem tendsto_edge_torus {ι : Type*} {l : Filter ι} {η : ι → ℝ} (hη0 : ∀ i, 0 < η i) {A : ι → ℕ} {t : ℝ}
    (ht : 0 < t) (hη : Tendsto η l (𝓝[>] 0)) (hA : Tendsto (fun i => (A i : ℝ) * η i ^ 2 / 6) l (𝓝 t)) :
    Tendsto (fun i => (edgeWeights (η i) (hη0 i)).Z (A i)) l (𝓝 (ymTorus t)) :=
  tendsto_edge_torus' hη0 ht (hη.mono_right (nhdsWithin_mono _ fun _ (hx : (0 : ℝ) < _) => hx.ne')) hA

/-- **In the degree**: the edge torus at `η = ½ log q` converges to `ymTorus t` when `q → 1⁺` and
`A (½ log q)²/6 → t`, the normalisation of `RH.YangMillsTheta.tendsto_hecke_torus`. -/
theorem tendsto_edge_torus_hecke {ι : Type*} {l : Filter ι} {q : ι → ℝ} (hq1 : ∀ i, 1 < q i) {A : ι → ℕ} {t : ℝ}
    (ht : 0 < t) (hq : Tendsto q l (𝓝[>] 1)) (hA : Tendsto (fun i => (A i : ℝ) * rapidity (q i) ^ 2 / 6) l (𝓝 t)) :
    Tendsto (fun i => (edgeWeights (rapidity (q i)) (rapidity_pos (hq1 i))).Z (A i)) l (𝓝 (ymTorus t)) :=
  tendsto_edge_torus' (fun i => rapidity_pos (hq1 i)) ht (tendsto_rapidity hq) hA

/-- **The Hecke-matched lattice torus and the edge torus above it have one limit**: for `q → 1⁺` with
`A (½ log q)²/6 → t > 0`, `A = (m + 1)(n + 1)`, the lattice torus at the matched coupling is below the edge torus at
every step and both converge to `ymTorus t`. -/
theorem hecke_edge_squeeze {ι : Type*} {l : Filter ι} {q : ι → ℝ} (hq1 : ∀ i, 1 < q i) {m n : ι → ℕ} {t : ℝ}
    (ht : 0 < t) (hq : Tendsto q l (𝓝[>] 1))
    (hA : Tendsto (fun i => (((m i + 1) * (n i + 1) : ℕ) : ℝ) * rapidity (q i) ^ 2 / 6) l (𝓝 t)) :
    (∀ i, YMCentre.Toy2D.torusZ (m i) (n i) (matchedCoupling (q i)) 0 /
        YMCentre.Toy2D.Zβ (matchedCoupling (q i)) ^ ((m i + 1) * (n i + 1)) ≤
      (edgeWeights (rapidity (q i)) (rapidity_pos (hq1 i))).Z ((m i + 1) * (n i + 1))) ∧
    Tendsto (fun i => YMCentre.Toy2D.torusZ (m i) (n i) (matchedCoupling (q i)) 0 /
        YMCentre.Toy2D.Zβ (matchedCoupling (q i)) ^ ((m i + 1) * (n i + 1))) l (𝓝 (ymTorus t)) ∧
    Tendsto (fun i => (edgeWeights (rapidity (q i)) (rapidity_pos (hq1 i))).Z ((m i + 1) * (n i + 1))) l
      (𝓝 (ymTorus t)) :=
  ⟨fun i => lattice_le_edge (hq1 i) (m i) (n i), tendsto_hecke_torus ht hq hA,
    tendsto_edge_torus_hecke hq1 ht hq hA⟩

end RH.TorusContinuum
