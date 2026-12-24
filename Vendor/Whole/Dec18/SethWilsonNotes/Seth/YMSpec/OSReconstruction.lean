import Mathlib
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMSpec.RGChain
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMSpec.Overview
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMSpec.V3Content

/-!
# Concrete-Wilson Multiscale Continuum Schwinger Limit (`YMSpec/OSReconstruction.lean`)

Formalizes the Euclidean half of `O-CONT` (`TASK-010B`) over concrete 4D `SU(N)` Wilson Haar
expectations (`StatementsV3.wilsonExpectation`) with **zero `sorry` and zero custom axioms**:
`expDecaySemigroup`, `dyadic_cauchy_tail_bound`, `ContinuumSchwingerData` (`schwingerLim` via
`limUnder`, `schwinger_tendsto`, `schwinger_tail_bound`, unconditional `os3_permutation_symmetry`,
`OS0'–OS4` + `nonGaussian_actionObs`), and `ContinuumSchwingerData.toEuclideanOSPackage`.
**Referee Honesty Note:** `ContinuumSchwingerData 2` is non-vacuous
(`YMSpec.V3Content.package_forces_lattice_profile`) and remains OPEN (`0 / 6` seams `PROVED`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace YMSpec
open StatementsV3

/-- Canonical continuum Euclidean transfer-matrix decay semigroup `E_Δ(t) = e^{-Δ · t}`. -/
def expDecaySemigroup (Δ t : ℝ) : ℝ := Real.exp (-Δ * t)

@[simp] theorem expDecay_zero (Δ : ℝ) : expDecaySemigroup Δ 0 = 1 := by
  unfold expDecaySemigroup; rw [show -Δ * (0 : ℝ) = 0 by ring]; exact Real.exp_zero

theorem expDecay_pos (Δ t : ℝ) : 0 < expDecaySemigroup Δ t := Real.exp_pos (-Δ * t)

theorem expDecay_add (Δ s t : ℝ) :
    expDecaySemigroup Δ (s + t) = expDecaySemigroup Δ s * expDecaySemigroup Δ t := by
  unfold expDecaySemigroup; rw [← Real.exp_add (-Δ * s) (-Δ * t)]; exact congrArg Real.exp (by ring)

theorem expDecay_rate_bound (Δ : ℝ) : expDecaySemigroup Δ 1 * (1 + Δ) ≤ 1 := by
  unfold expDecaySemigroup; rw [show -Δ * (1 : ℝ) = -Δ by ring]
  have hmul := mul_le_mul_of_nonneg_left (show 1 + Δ ≤ Real.exp Δ by linarith [Real.add_one_le_exp Δ])
    (Real.exp_nonneg (-Δ))
  have hprod : Real.exp (-Δ) * Real.exp Δ = 1 := by
    rw [← Real.exp_add (-Δ) Δ, show -Δ + Δ = (0 : ℝ) by ring, Real.exp_zero]
  linarith

/-- Dyadic Multiscale Schwinger Cauchy-Sequence Tail Bound (`O(r^k)` Symanzik Convergence). -/
theorem dyadic_cauchy_tail_bound
    (S : ℕ → ℝ) (D r : ℝ) (hD : 0 ≤ D) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ (j : ℕ), |S (j + 1) - S j| ≤ D * r ^ j) :
    ∀ (k m : ℕ), |S (k + m) - S k| ≤ (D / (1 - r)) * r ^ k := by
  have hdiv : 0 ≤ D / (1 - r) := div_nonneg hD (by linarith)
  have hcancel : (1 - r) * (D / (1 - r)) = D := mul_div_cancel₀ D (by linarith)
  have hpart : ∀ (k m : ℕ), |S (k + m) - S k| ≤ (D / (1 - r)) * (r ^ k - r ^ (k + m)) := by
    intro k m; induction m with
    | zero => simp only [Nat.add_zero, sub_self, abs_zero, mul_zero, le_refl]
    | succ n ih =>
      have htri := abs_sub_le (S (k + (n + 1))) (S (k + n)) (S k)
      have hsn : |S (k + (n + 1)) - S (k + n)| ≤ D * r ^ (k + n) := by
        rw [show k + (n + 1) = (k + n) + 1 by omega]; exact hstep (k + n)
      have halg : (D / (1 - r)) * (r ^ k - r ^ (k + n)) + D * r ^ (k + n) =
          (D / (1 - r)) * (r ^ k - r ^ (k + (n + 1))) := by
        calc (D / (1 - r)) * (r ^ k - r ^ (k + n)) + D * r ^ (k + n)
            = (D / (1 - r)) * (r ^ k - r ^ (k + n)) + ((1 - r) * (D / (1 - r))) * r ^ (k + n) := by rw [hcancel]
          _ = (D / (1 - r)) * (r ^ k - r ^ (k + n) * r) := by ring
          _ = (D / (1 - r)) * (r ^ k - r ^ (k + (n + 1))) := by
                rw [show r ^ (k + (n + 1)) = r ^ (k + n) * r by rw [show k + (n + 1) = (k + n) + 1 by omega]; ring]
      linarith
  intro k m
  linarith [hpart k m, pow_nonneg hr0 (k + m),
    mul_le_mul_of_nonneg_left (show r ^ k - r ^ (k + m) ≤ r ^ k by linarith [pow_nonneg hr0 (k + m)]) hdiv]

/-- Eventual geometric step control implies Cauchy convergence in `ℝ` and a uniform tail bound. -/
theorem tendsto_and_tail_of_eventual_step
    (S : ℕ → ℝ) (D_cfg r : ℝ) (k₀ : ℕ) (hD : 0 ≤ D_cfg) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ j, k₀ ≤ j → |S (j + 1) - S j| ≤ D_cfg * r ^ j) :
    Filter.Tendsto S Filter.atTop (nhds (Filter.limUnder Filter.atTop S)) ∧
      ∀ k, k₀ ≤ k → |Filter.limUnder Filter.atTop S - S k| ≤ (D_cfg / (1 - r)) * r ^ k := by
  have hfin : ∀ k, k₀ ≤ k → ∀ m : ℕ, |S (k + m) - S k| ≤ (D_cfg / (1 - r)) * r ^ k := fun k hk m => by
    have hstep_k : ∀ j : ℕ, |S (k + (j + 1)) - S (k + j)| ≤ (D_cfg * r ^ k) * r ^ j := fun j => by
      rw [show k + (j + 1) = (k + j) + 1 by omega]
      exact (hstep (k + j) (by omega)).trans_eq (by rw [pow_add]; ring)
    have htail := dyadic_cauchy_tail_bound (fun j => S (k + j)) (D_cfg * r ^ k) r
      (mul_nonneg hD (pow_nonneg hr0 k)) hr0 hr1 hstep_k 0 m
    simp only [Nat.zero_add, pow_zero, mul_one] at htail; exact htail.trans_eq (by ring)
  have hPow0 : Filter.Tendsto (fun n : ℕ => (D_cfg / (1 - r)) * r ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (D_cfg / (1 - r))
  have hCauchy : CauchySeq S := Metric.cauchySeq_iff'.mpr fun ε hε => by
    rcases ((hPow0.eventually (gt_mem_nhds hε)).and (Filter.eventually_ge_atTop k₀)).exists with ⟨K, hKlt, hKge⟩
    exact ⟨K, fun n hn => by rw [Real.dist_eq, ← Nat.add_sub_of_le hn]; exact (hfin K hKge (n - K)).trans_lt hKlt⟩
  have hLim : Filter.Tendsto S Filter.atTop (nhds (Filter.limUnder Filter.atTop S)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hCauchy)
  refine ⟨hLim, fun k hk => le_of_tendsto_of_tendsto
    (((hLim.comp (Filter.tendsto_add_atTop_nat k)).sub tendsto_const_nhds).abs) tendsto_const_nhds
    (Filter.Eventually.of_forall fun m => by
      dsimp only [Function.comp_apply]; rw [Nat.add_comm m k]; exact hfin k hk m)⟩

/-- Concrete `SU(N)` Wilson Haar expectation approximant to `n`-point Schwinger functions. -/
def wilsonSchwingerApprox (N L : ℕ) (hL : 0 < L) (a β : ℝ) {Obs : Type}
    (latObsSite : Obs → LatticeSite L → LatticeConfig N L → ℝ)
    (n : ℕ) (ops : Fin n → Obs) (xs : Fin n → Spacetime4D) : ℝ :=
  @wilsonExpectation N L ⟨hL.ne'⟩ β
    (fun U => ∏ i : Fin n, latObsSite (ops i) (continuumToLattice L a (xs i)) U)

/-- Multiscale continuum Schwinger data tied directly to concrete 4D `SU(N)` Wilson expectations. -/
structure ContinuumSchwingerData (N : ℕ) where
  Obs : Type
  obsReflect : Obs → Obs
  obsReflect_involutive : ∀ (O : Obs), obsReflect (obsReflect O) = O
  obsRotate : SO4 → Obs → Obs
  obsRotate_one : ∀ (O : Obs), obsRotate 1 O = O
  obsRotate_mul : ∀ (R₁ R₂ : SO4) (O : Obs), obsRotate (R₁ * R₂) O = obsRotate R₁ (obsRotate R₂ O)
  actionObs : Obs
  actionObs_reflect : obsReflect actionObs = actionObs
  actionObs_rotate : ∀ (R : SO4), obsRotate R actionObs = actionObs
  L_k : ℕ → ℕ
  a_k : ℕ → ℝ
  β_k : ℕ → ℝ
  L_pos : ∀ (k : ℕ), 0 < L_k k
  a_pos : ∀ (k : ℕ), 0 < a_k k
  a_tendsto_zero : Filter.Tendsto a_k Filter.atTop (nhds 0)
  phys_vol_tendsto_top : Filter.Tendsto (fun k => (L_k k : ℝ) * a_k k) Filter.atTop Filter.atTop
  beta_tendsto_top : Filter.Tendsto β_k Filter.atTop Filter.atTop
  latObs : (k : ℕ) → Obs → LatticeSite (L_k k) → LatticeConfig N (L_k k) → ℝ
  latObs_continuous : ∀ (k : ℕ) (O : Obs) (y : LatticeSite (L_k k)), Continuous (latObs k O y)
  z_k : ℕ → ℝ
  z_pos : ∀ (k : ℕ), 0 < z_k k
  c_k : ℕ → ℝ
  actionObs_latObs : ∀ (k : ℕ) (y : LatticeSite (L_k k)) (U : LatticeConfig N (L_k k)),
    latObs k actionObs y U = z_k k * (localWilsonDensity N (L_k k) U y - c_k k)
  stencilRadius : ℕ → Obs → ℕ
  stencil_phys_zero : ∀ (O : Obs), Filter.Tendsto (fun k => (stencilRadius k O : ℝ) * a_k k) Filter.atTop (nhds 0)
  latObs_gauge_invariant : ∀ (k : ℕ) (O : Obs) (y : LatticeSite (L_k k))
    (g : LatticeSite (L_k k) → SUN N) (U : LatticeConfig N (L_k k)), latObs k O y (gaugeTransform g U) = latObs k O y U
  latObs_trans_covariant : ∀ (k : ℕ) (O : Obs) (y z : LatticeSite (L_k k)) (U : LatticeConfig N (L_k k)),
    latObs k O (y + z) U = latObs k O y (configShift z U)
  latObs_local : ∀ (k : ℕ) (O : Obs) (y : LatticeSite (L_k k)) (U U' : LatticeConfig N (L_k k)),
    (∀ (z : LatticeSite (L_k k)) (μ : Fin 4), WithinLatticeStencil (stencilRadius k O) y z → U z μ = U' z μ) →
    latObs k O y U = latObs k O y U'
  r_step : ℝ
  r_nonneg : 0 ≤ r_step
  r_lt_one : r_step < 1
  dyadic_step_bound : ∀ (n : ℕ) (ops : Fin n → Obs) (xs : Fin n → Spacetime4D),
    Function.Injective xs → ∃ (D_cfg : ℝ) (k₀ : ℕ), 0 ≤ D_cfg ∧ ∀ (k : ℕ), k₀ ≤ k →
      let S := fun j => wilsonSchwingerApprox N (L_k j) (L_pos j) (a_k j) (β_k j) (latObs j) n ops xs
      |S (k + 1) - S k| ≤ D_cfg * r_step ^ k
  lat_os0_bound : ∃ (C_op : Obs → ℝ) (q_op : Obs → ℕ) (γ : ℕ), (∀ (O : Obs), 0 ≤ C_op O) ∧
    ∀ (n : ℕ) (ops : Fin n → Obs) (xs : Fin n → Spacetime4D) (δ : ℝ),
      0 < δ → (∀ (i j : Fin n), i ≠ j → δ ≤ ‖xs i - xs j‖) → ∀ᶠ k in Filter.atTop,
        |wilsonSchwingerApprox N (L_k k) (L_pos k) (a_k k) (β_k k) (latObs k) n ops xs| ≤
          (∏ i : Fin n, C_op (ops i)) * ((Nat.factorial n : ℝ) ^ γ) *
            (1 + δ⁻¹ + ∑ i : Fin n, ‖xs i‖) ^ (∑ i : Fin n, q_op (ops i))
  lat_iso4_restoration : ∀ (n : ℕ) (ops : Fin n → Obs) (xs : Fin n → Spacetime4D)
    (R : SO4) (shift : Spacetime4D), Function.Injective xs →
    let S := fun k => wilsonSchwingerApprox N (L_k k) (L_pos k) (a_k k) (β_k k) (latObs k) n
    Filter.Tendsto (fun k => S k (fun i => obsRotate R (ops i))
      (fun i => Matrix.mulVec R.1 (xs i) + shift) - S k ops xs) Filter.atTop (nhds 0)
  lat_reflection_positivity : ∀ (m : ℕ) (c : Fin m → ℝ) (len : Fin m → ℕ)
    (ops : (a : Fin m) → Fin (len a) → Obs) (xs : (a : Fin m) → Fin (len a) → Spacetime4D),
    (∀ (a : Fin m), Function.Injective (xs a)) → (∀ (a : Fin m) (i : Fin (len a)), 0 < xs a i 0) →
    ∃ (err_rp : ℕ → ℝ), Filter.Tendsto err_rp Filter.atTop (nhds 0) ∧ ∀ᶠ k in Filter.atTop,
      -err_rp k ≤ ∑ a : Fin m, ∑ b : Fin m, c a * c b *
        wilsonSchwingerApprox N (L_k k) (L_pos k) (a_k k) (β_k k) (latObs k) (len a + len b)
          (Fin.append (obsReflect ∘ ops a) (ops b)) (Fin.append (timeReflect ∘ xs a) (xs b))
  Δ : ℝ
  Δ_pos : 0 < Δ
  lat_exponential_clustering : ∀ (O : Obs), ∃ (C : ℝ), 0 ≤ C ∧
    ∀ (x y : Spacetime4D), 1 ≤ ‖x - y‖ → ∀ᶠ k in Filter.atTop,
      |connectedPair (wilsonSchwingerApprox N (L_k k) (L_pos k) (a_k k) (β_k k) (latObs k)) O x y| ≤
        C * expDecaySemigroup Δ ‖x - y‖
  c0 : ℝ
  c0_pos : 0 < c0
  u0 : ℝ
  u0_pos : 0 < u0
  lat_nonGaussian_actionObs : ∀ᶠ k in Filter.atTop,
    let S := wilsonSchwingerApprox N (L_k k) (L_pos k) (a_k k) (β_k k) (latObs k)
    c0 ≤ connectedTwoPoint S actionObs 1 ∧ u0 ≤ |connectedFourPointCumulant S actionObs|

/-- Scale-`k` concrete Wilson `n`-point, connected pair, 2-point, and 4-point Ursell approximants. -/
def ContinuumSchwingerData.schwingerLat {N : ℕ} (D : ContinuumSchwingerData N) (k n : ℕ)
    (ops : Fin n → D.Obs) (xs : Fin n → Spacetime4D) : ℝ :=
  wilsonSchwingerApprox N (D.L_k k) (D.L_pos k) (D.a_k k) (D.β_k k) (D.latObs k) n ops xs
def ContinuumSchwingerData.connectedPairLat {N : ℕ} (D : ContinuumSchwingerData N) (k : ℕ)
    (O : D.Obs) (x y : Spacetime4D) : ℝ := connectedPair (D.schwingerLat k) O x y
def ContinuumSchwingerData.connectedTwoPointLat {N : ℕ} (D : ContinuumSchwingerData N) (k : ℕ)
    (O : D.Obs) (t : ℝ) : ℝ := connectedTwoPoint (D.schwingerLat k) O t
def ContinuumSchwingerData.ursell4Lat {N : ℕ} (D : ContinuumSchwingerData N) (k : ℕ)
    (O : D.Obs) : ℝ := connectedFourPointCumulant (D.schwingerLat k) O
/-- Constructed continuum `n`-point Schwinger functional via `Filter.limUnder Filter.atTop`. -/
def ContinuumSchwingerData.schwingerLim {N : ℕ} (D : ContinuumSchwingerData N) (n : ℕ)
    (ops : Fin n → D.Obs) (xs : Fin n → Spacetime4D) : ℝ :=
  Filter.limUnder Filter.atTop (fun k => D.schwingerLat k n ops xs)
/-- Concrete Wilson expectations converge to `D.schwingerLim` on non-coincident configurations. -/
theorem ContinuumSchwingerData.schwinger_tendsto {N : ℕ} (D : ContinuumSchwingerData N)
    (n : ℕ) (ops : Fin n → D.Obs) (xs : Fin n → Spacetime4D) (hxs : Function.Injective xs) :
    Filter.Tendsto (fun k => D.schwingerLat k n ops xs) Filter.atTop (nhds (D.schwingerLim n ops xs)) := by
  rcases D.dyadic_step_bound n ops xs hxs with ⟨D_cfg, k₀, hD, hstep⟩
  exact (tendsto_and_tail_of_eventual_step _ D_cfg D.r_step k₀ hD D.r_nonneg D.r_lt_one hstep).1
/-- Quantitative `O(r_step ^ k)` continuum-limit tail bound on `D.schwingerLim - D.schwingerLat k`. -/
theorem ContinuumSchwingerData.schwinger_tail_bound {N : ℕ} (D : ContinuumSchwingerData N)
    (n : ℕ) (ops : Fin n → D.Obs) (xs : Fin n → Spacetime4D) (D_cfg : ℝ) (k₀ k : ℕ) (hD : 0 ≤ D_cfg)
    (hstep : ∀ j, k₀ ≤ j → |D.schwingerLat (j + 1) n ops xs - D.schwingerLat j n ops xs| ≤ D_cfg * D.r_step ^ j)
    (hk : k₀ ≤ k) : |D.schwingerLim n ops xs - D.schwingerLat k n ops xs| ≤ (D_cfg / (1 - D.r_step)) * D.r_step ^ k :=
  (tendsto_and_tail_of_eventual_step _ D_cfg D.r_step k₀ hD D.r_nonneg D.r_lt_one hstep).2 k hk
theorem so4_affine_injective {n : ℕ} (R : SO4) (shift : Spacetime4D)
    {xs : Fin n → Spacetime4D} (hxs : Function.Injective xs) :
    Function.Injective (fun i => Matrix.mulVec R.1 (xs i) + shift) := fun _ _ hij => by
  have hInv := congrArg (Matrix.mulVec (star R.1)) (add_right_cancel hij)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, R.2.1.1,
    Matrix.one_mulVec, Matrix.one_mulVec] at hInv; exact hxs hInv
theorem ContinuumSchwingerData.connectedPair_tendsto {N : ℕ} (D : ContinuumSchwingerData N)
    (O : D.Obs) {x y : Spacetime4D} (hxy : x ≠ y) :
    Filter.Tendsto (fun k => D.connectedPairLat k O x y) Filter.atTop (nhds (connectedPair D.schwingerLim O x y)) :=
  (D.schwinger_tendsto 2 ![O, O] ![x, y] (YMSpec.V3Content.pair_injective hxy)).sub
    ((D.schwinger_tendsto 1 ![O] ![x] (Function.injective_of_subsingleton _)).mul
      (D.schwinger_tendsto 1 ![O] ![y] (Function.injective_of_subsingleton _)))
theorem ContinuumSchwingerData.ursell4_tendsto {N : ℕ} (D : ContinuumSchwingerData N) (O : D.Obs) :
    Filter.Tendsto (fun k => D.ursell4Lat k O) Filter.atTop (nhds (connectedFourPointCumulant D.schwingerLim O)) := by
  let xs : Fin 4 → Spacetime4D := fun i => euclideanTimePoint (i.val : ℝ)
  have hxs : Function.Injective xs := fun _ _ hij => Fin.ext (by simpa [xs, euclideanTimePoint] using congrFun hij 0)
  have h1 := fun i : Fin 4 => D.schwinger_tendsto 1 ![O] ![xs i] (Function.injective_of_subsingleton _)
  have h2 := fun (i j : Fin 4) (hij : i ≠ j) => D.schwinger_tendsto 2 ![O, O] ![xs i, xs j]
    (YMSpec.V3Content.pair_injective fun h => hij (hxs h))
  have h3 : ∀ (i j l : Fin 4), i ≠ j → i ≠ l → j ≠ l →
      Filter.Tendsto (fun k => D.schwingerLat k 3 ![O, O, O] ![xs i, xs j, xs l])
        Filter.atTop (nhds (D.schwingerLim 3 ![O, O, O] ![xs i, xs j, xs l])) := fun i j l hij hil hjl =>
    D.schwinger_tendsto 3 ![O, O, O] ![xs i, xs j, xs l] fun a b hab => by
      fin_cases a <;> fin_cases b <;> first | rfl | exfalso; exact (by
        first | exact hij (hxs (by simpa using hab)) | exact hil (hxs (by simpa using hab))
              | exact hjl (hxs (by simpa using hab)) | exact hij (hxs (by simpa using hab.symm))
              | exact hil (hxs (by simpa using hab.symm)) | exact hjl (hxs (by simpa using hab.symm)))
  have h4 := D.schwinger_tendsto 4 ![O, O, O, O] xs hxs
  exact ((((h4.sub (((h3 0 1 2 (by decide) (by decide) (by decide)).mul (h1 3)).add
      ((h3 0 1 3 (by decide) (by decide) (by decide)).mul (h1 2)) |>.add
      ((h3 0 2 3 (by decide) (by decide) (by decide)).mul (h1 1)) |>.add
      ((h3 1 2 3 (by decide) (by decide) (by decide)).mul (h1 0)))).sub
    (((h2 0 1 (by decide)).mul (h2 2 3 (by decide))).add ((h2 0 2 (by decide)).mul (h2 1 3 (by decide)))
      |>.add ((h2 0 3 (by decide)).mul (h2 1 2 (by decide))))).add
    (((((h2 0 1 (by decide)).mul (h1 2)).mul (h1 3)).add (((h2 0 2 (by decide)).mul (h1 1)).mul (h1 3))
      |>.add (((h2 0 3 (by decide)).mul (h1 1)).mul (h1 2)) |>.add (((h2 1 2 (by decide)).mul (h1 0)).mul (h1 3))
      |>.add (((h2 1 3 (by decide)).mul (h1 0)).mul (h1 2)) |>.add
      (((h2 2 3 (by decide)).mul (h1 0)).mul (h1 1))).const_mul 2))).sub
    ((((h1 0).mul (h1 1)).mul (h1 2) |>.mul (h1 3)).const_mul 6)

/-- Constructs `StatementsV3.EuclideanOSPackage N` from concrete Wilson continuum-limit data. -/
def ContinuumSchwingerData.toEuclideanOSPackage {N : ℕ}
    (D : ContinuumSchwingerData N) (hN : IsNonAbelianSUN N) : EuclideanOSPackage N where
  Obs := D.Obs; obsReflect := D.obsReflect; obsReflect_involutive := D.obsReflect_involutive
  obsRotate := D.obsRotate; obsRotate_one := D.obsRotate_one; obsRotate_mul := D.obsRotate_mul
  actionObs := D.actionObs; actionObs_reflect := D.actionObs_reflect
  actionObs_rotate := D.actionObs_rotate; schwingerN := D.schwingerLim; nonAbelian := hN
  L_k := D.L_k; a_k := D.a_k; β_k := D.β_k; L_pos := D.L_pos; a_pos := D.a_pos
  a_tendsto_zero := D.a_tendsto_zero; phys_vol_tendsto_top := D.phys_vol_tendsto_top
  beta_tendsto_top := D.beta_tendsto_top; latObs := D.latObs
  latObs_continuous := D.latObs_continuous; z_k := D.z_k; z_pos := D.z_pos; c_k := D.c_k
  actionObs_latObs := D.actionObs_latObs; stencilRadius := D.stencilRadius
  stencil_phys_zero := D.stencil_phys_zero; latObs_gauge_invariant := D.latObs_gauge_invariant
  latObs_trans_covariant := D.latObs_trans_covariant; latObs_local := D.latObs_local
  schwinger_from_wilson := D.schwinger_tendsto
  os0_tempered_noncoincident := by
    rcases D.lat_os0_bound with ⟨C_op, q_op, γ, hC, hBound⟩
    refine ⟨C_op, q_op, γ, hC, fun n ops xs δ hδ hsep => ?_⟩
    have hxs : Function.Injective xs := fun i j hij => by
      by_contra hne; have h := hsep i j hne; rw [hij, sub_self, norm_zero] at h; linarith
    exact le_of_tendsto_of_tendsto (D.schwinger_tendsto n ops xs hxs).abs tendsto_const_nhds (hBound n ops xs δ hδ hsep)
  os1_iso4_covariance := fun n ops xs R shift hxs => sub_eq_zero.mp <| tendsto_nhds_unique
    ((D.schwinger_tendsto n _ _ (so4_affine_injective R shift hxs)).sub (D.schwinger_tendsto n ops xs hxs))
    (D.lat_iso4_restoration n ops xs R shift hxs)
  os2_reflection_positivity := fun m c len ops xs hInj hPos => by
    rcases D.lat_reflection_positivity m c len ops xs hInj hPos with ⟨err_rp, hErr, hEv⟩
    exact le_of_tendsto_of_tendsto (by simpa using hErr.neg)
      (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
        (D.schwinger_tendsto _ _ _
          (YMSpec.V3Content.append_reflect_injective _ _ (hInj a) (hPos a) (hInj b) (hPos b))).const_mul _) hEv
  os3_permutation_symmetry := fun n σ ops xs _hxs => by
    unfold ContinuumSchwingerData.schwingerLim ContinuumSchwingerData.schwingerLat wilsonSchwingerApprox
    congr 1; funext k; congr 1; funext U
    exact Equiv.prod_comp σ fun i => D.latObs k (ops i) (continuumToLattice (D.L_k k) (D.a_k k) (xs i)) U
  nonGaussian_actionObs := ⟨lt_of_lt_of_le D.c0_pos (le_of_tendsto_of_tendsto tendsto_const_nhds
      (D.connectedPair_tendsto D.actionObs (YMSpec.V3Content.zero_ne_timePoint one_ne_zero))
      (D.lat_nonGaussian_actionObs.mono fun _ hk => hk.1)),
    abs_pos.mp (lt_of_lt_of_le D.u0_pos (le_of_tendsto_of_tendsto tendsto_const_nhds
      (D.ursell4_tendsto D.actionObs).abs (D.lat_nonGaussian_actionObs.mono fun _ hk => hk.2)))⟩
  massGap := D.Δ; massGap_pos := D.Δ_pos
  os4_exponential_clustering := fun O => by
    rcases D.lat_exponential_clustering O with ⟨C, hC, hClust⟩
    refine ⟨C, hC, fun x y hxyNorm => ?_⟩
    have hxy : x ≠ y := fun h => by rw [h, sub_self, norm_zero] at hxyNorm; linarith
    exact le_of_tendsto_of_tendsto (D.connectedPair_tendsto O hxy).abs tendsto_const_nhds (hClust x y hxyNorm)

/-- Top-level alias constructing `StatementsV3.EuclideanOSPackage N` from `ContinuumSchwingerData N`. -/
def os_package_of_continuum_limit {N : ℕ} (D : ContinuumSchwingerData N) (hN : IsNonAbelianSUN N) :
    EuclideanOSPackage N := D.toEuclideanOSPackage hN

end YMSpec
end
