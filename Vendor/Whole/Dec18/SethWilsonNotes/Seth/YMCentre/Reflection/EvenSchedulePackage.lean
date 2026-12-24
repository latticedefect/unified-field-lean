import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Reflection.ContinuumDischarge

/-! # Even-Torus Continuum Package & `OS2` Positivity Discharge (`EvenSchedulePackage.lean`)
**Status:** `[AUTHOR: Antigravity — pending Claude 3-Lens review]` (`clay_complete = false`, `0` Clay seams `PROVED`).
Exact open-hypothesis accounting along even torus schedules `L_k k = 2 * M_k k` (`C-1` / `B-2` / `B-3`):
1. Genuinely **discharges `lat_reflection_positivity` (`OS2` positivity, `0` RP assumption)** from
   `wilsonExpectation_siteReflection_gram_nonneg` + `eventually_latObs_supportedOnPosHalf`.
2. **Re-expresses `OSReflectionInvariant`** at lattice level (does **not** eliminate it) as the `r₂ = 0`
   slice (`lat_reflect_shift_single`) of the open field `lat_reflect_shift_zero` (`Θ`-covariance +
   floor/`-e_0` shift + equicontinuity; carries no positivity and no gap; see
   `OSRegularDischarge.continuum_reflect_shift_single_iff_osReflectionInvariant` and `SeparatedReflectShift`). -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace YMCentre.Reflection
open StatementsV3 Filter YMCentre.Literature YMCentre.OSGapSchedule

theorem even_pos {M : ℕ} (hM : 0 < M) : 0 < 2 * M := by omega

/-- Multiscale continuum Schwinger data on **even** periodic tori `L_k k = 2 * M_k k`, discharging
`lat_reflection_positivity` (`OS2` positivity) while relocating `OSReflectionInvariant` into the
`r₂ = 0` slice of the open field `lat_reflect_shift_zero` (`B-2` / `B-3`). -/
structure EvenContinuumSchwingerData (N : ℕ) where
  Obs : Type
  obsReflect : Obs → Obs
  obsReflect_involutive : ∀ (O : Obs), obsReflect (obsReflect O) = O
  obsRotate : SO4 → Obs → Obs
  obsRotate_one : ∀ (O : Obs), obsRotate 1 O = O
  obsRotate_mul : ∀ (R₁ R₂ : SO4) (O : Obs), obsRotate (R₁ * R₂) O = obsRotate R₁ (obsRotate R₂ O)
  actionObs : Obs
  actionObs_reflect : obsReflect actionObs = actionObs
  actionObs_rotate : ∀ (R : SO4), obsRotate R actionObs = actionObs
  M_k : ℕ → ℕ
  a_k : ℕ → ℝ
  β_k : ℕ → ℝ
  M_pos : ∀ (k : ℕ), 0 < M_k k
  a_pos : ∀ (k : ℕ), 0 < a_k k
  a_tendsto_zero : Tendsto a_k atTop (nhds 0)
  phys_vol_tendsto_top : Tendsto (fun k => ((2 * M_k k : ℕ) : ℝ) * a_k k) atTop atTop
  beta_tendsto_top : Tendsto β_k atTop atTop
  latObs : (k : ℕ) → Obs → LatticeSite (2 * M_k k) → LatticeConfig N (2 * M_k k) → ℝ
  latObs_continuous : ∀ (k : ℕ) (O : Obs) (y : LatticeSite (2 * M_k k)), Continuous (latObs k O y)
  z_k : ℕ → ℝ
  z_pos : ∀ (k : ℕ), 0 < z_k k
  c_k : ℕ → ℝ
  actionObs_latObs : ∀ (k : ℕ) (y : LatticeSite (2 * M_k k)) (U : LatticeConfig N (2 * M_k k)),
    latObs k actionObs y U = z_k k * (localWilsonDensity N (2 * M_k k) U y - c_k k)
  stencilRadius : ℕ → Obs → ℕ
  stencil_phys_zero : ∀ (O : Obs), Tendsto (fun k => (stencilRadius k O : ℝ) * a_k k) atTop (nhds 0)
  latObs_gauge_invariant : ∀ (k : ℕ) (O : Obs) (y : LatticeSite (2 * M_k k))
    (g : LatticeSite (2 * M_k k) → SUN N) (U : LatticeConfig N (2 * M_k k)), latObs k O y (gaugeTransform g U) = latObs k O y U
  latObs_trans_covariant : ∀ (k : ℕ) (O : Obs) (y z : LatticeSite (2 * M_k k)) (U : LatticeConfig N (2 * M_k k)),
    latObs k O (y + z) U = latObs k O y (configShift z U)
  latObs_local : ∀ (k : ℕ) (O : Obs) (y : LatticeSite (2 * M_k k)) (U U' : LatticeConfig N (2 * M_k k)),
    (∀ (z : LatticeSite (2 * M_k k)) (μ : Fin 4), WithinLatticeStencil (stencilRadius k O) y z → U z μ = U' z μ) →
    latObs k O y U = latObs k O y U'
  r_step : ℝ
  r_nonneg : 0 ≤ r_step
  r_lt_one : r_step < 1
  dyadic_step_bound : ∀ (n : ℕ) (ops : Fin n → Obs) (xs : Fin n → Spacetime4D),
    Function.Injective xs → ∃ (D_cfg : ℝ) (k₀ : ℕ), 0 ≤ D_cfg ∧ ∀ (k : ℕ), k₀ ≤ k →
      let S := fun j => YMSpec.wilsonSchwingerApprox N (2 * M_k j) (even_pos (M_pos j)) (a_k j) (β_k j) (latObs j) n ops xs
      |S (k + 1) - S k| ≤ D_cfg * r_step ^ k
  lat_os0_bound : ∃ (C_op : Obs → ℝ) (q_op : Obs → ℕ) (γ : ℕ), (∀ (O : Obs), 0 ≤ C_op O) ∧
    ∀ (n : ℕ) (ops : Fin n → Obs) (xs : Fin n → Spacetime4D) (δ : ℝ), 0 < δ → (∀ (i j : Fin n), i ≠ j → δ ≤ ‖xs i - xs j‖) →
      ∀ᶠ k in atTop, |YMSpec.wilsonSchwingerApprox N (2 * M_k k) (even_pos (M_pos k)) (a_k k) (β_k k) (latObs k) n ops xs| ≤
        (∏ i : Fin n, C_op (ops i)) * ((Nat.factorial n : ℝ) ^ γ) * (1 + δ⁻¹ + ∑ i : Fin n, ‖xs i‖) ^ (∑ i : Fin n, q_op (ops i))
  lat_iso4_restoration : ∀ (n : ℕ) (ops : Fin n → Obs) (xs : Fin n → Spacetime4D) (R : SO4) (shift : Spacetime4D),
    Function.Injective xs → let S := fun k => YMSpec.wilsonSchwingerApprox N (2 * M_k k) (even_pos (M_pos k)) (a_k k) (β_k k) (latObs k) n
    Tendsto (fun k => S k (fun i => obsRotate R (ops i)) (fun i => Matrix.mulVec R.1 (xs i) + shift) - S k ops xs) atTop (nhds 0)
  /-- Open reflection-shift premise (`B-2` / `B-3`): bundles lattice `Θ`-covariance, the floor/`-e_0`
  shift, and equicontinuity (open, no positivity, no gap; `r₂ = 0` slice `↔ OSReflectionInvariant`). -/
  lat_reflect_shift_zero : ∀ (r₁ r₂ : ℕ) (ops₁ : Fin r₁ → Obs) (ops₂ : Fin r₂ → Obs)
    (xs₁ : Fin r₁ → Spacetime4D) (xs₂ : Fin r₂ → Spacetime4D), Function.Injective (Fin.append (timeReflect ∘ xs₁) xs₂) →
    Tendsto (fun k =>
      @wilsonExpectation N (2 * M_k k) ⟨(even_pos (M_pos k)).ne'⟩ (β_k k) (fun U =>
        (∏ i : Fin r₁, latObs k (obsReflect (ops₁ i)) (continuumToLattice (2 * M_k k) (a_k k) (timeReflect (xs₁ i))) U) *
        (∏ j : Fin r₂, latObs k (ops₂ j) (continuumToLattice (2 * M_k k) (a_k k) (xs₂ j)) U)) -
      @wilsonExpectation N (2 * M_k k) ⟨(even_pos (M_pos k)).ne'⟩ (β_k k) (fun U =>
        (∏ i : Fin r₁, latObs k (ops₁ i) (continuumToLattice (2 * M_k k) (a_k k) (xs₁ i)) (siteReflectConfig U)) *
        (∏ j : Fin r₂, latObs k (ops₂ j) (continuumToLattice (2 * M_k k) (a_k k) (xs₂ j)) U))) atTop (nhds 0)
  Δ : ℝ
  Δ_pos : 0 < Δ
  lat_exponential_clustering : ∀ (O : Obs), ∃ (C : ℝ), 0 ≤ C ∧ ∀ (x y : Spacetime4D), 1 ≤ ‖x - y‖ → ∀ᶠ k in atTop,
    |connectedPair (YMSpec.wilsonSchwingerApprox N (2 * M_k k) (even_pos (M_pos k)) (a_k k) (β_k k) (latObs k)) O x y| ≤
      C * YMSpec.expDecaySemigroup Δ ‖x - y‖
  c0 : ℝ
  c0_pos : 0 < c0
  u0 : ℝ
  u0_pos : 0 < u0
  lat_nonGaussian_actionObs : ∀ᶠ k in atTop,
    let S := YMSpec.wilsonSchwingerApprox N (2 * M_k k) (even_pos (M_pos k)) (a_k k) (β_k k) (latObs k)
    c0 ≤ connectedTwoPoint S actionObs 1 ∧ u0 ≤ |connectedFourPointCumulant S actionObs|

abbrev EvenContinuumSchwingerData.L_k {N : ℕ} (E : EvenContinuumSchwingerData N) (k : ℕ) : ℕ := 2 * E.M_k k
theorem EvenContinuumSchwingerData.L_pos {N : ℕ} (E : EvenContinuumSchwingerData N) (k : ℕ) : 0 < E.L_k k := even_pos (E.M_pos k)

/-- Genuine discharge of `lat_reflection_positivity` (`OS2` positivity) along `L_k k = 2 * M_k k`
from `wilsonExpectation_siteReflection_gram_nonneg` + `E.lat_reflect_shift_zero`. -/
theorem EvenContinuumSchwingerData.lat_reflection_positivity {N : ℕ} (E : EvenContinuumSchwingerData N)
    (m : ℕ) (c : Fin m → ℝ) (len : Fin m → ℕ) (ops : (a : Fin m) → Fin (len a) → E.Obs)
    (xs : (a : Fin m) → Fin (len a) → Spacetime4D) (hInj : ∀ a, Function.Injective (xs a))
    (hPos : ∀ a i, 0 < xs a i 0) : ∃ (err_rp : ℕ → ℝ), Tendsto err_rp atTop (nhds 0) ∧ ∀ᶠ k in atTop,
      -err_rp k ≤ ∑ a : Fin m, ∑ b : Fin m, c a * c b *
        YMSpec.wilsonSchwingerApprox N (E.L_k k) (E.L_pos k) (E.a_k k) (E.β_k k) (E.latObs k)
          (len a + len b) (Fin.append (E.obsReflect ∘ ops a) (ops b)) (Fin.append (timeReflect ∘ xs a) (xs b)) := by
  let G : (k : ℕ) → Fin m → LatticeConfig N (2 * E.M_k k) → ℝ := fun k a U =>
    ∏ i : Fin (len a), E.latObs k (ops a i) (continuumToLattice (2 * E.M_k k) (E.a_k k) (xs a i)) U
  let W_site : ℕ → Fin m → Fin m → ℝ := fun k a b =>
    @wilsonExpectation N (2 * E.M_k k) ⟨(even_pos (E.M_pos k)).ne'⟩ (E.β_k k) (fun U => G k a (siteReflectConfig U) * G k b U)
  let W_approx : ℕ → Fin m → Fin m → ℝ := fun k a b =>
    YMSpec.wilsonSchwingerApprox N (E.L_k k) (E.L_pos k) (E.a_k k) (E.β_k k) (E.latObs k)
      (len a + len b) (Fin.append (E.obsReflect ∘ ops a) (ops b)) (Fin.append (timeReflect ∘ xs a) (xs b))
  refine ⟨fun k => ∑ a : Fin m, ∑ b : Fin m, (c a * c b * W_site k a b - c a * c b * W_approx k a b), ?_, ?_⟩
  · have hTerm : ∀ a b : Fin m,
        Tendsto (fun k => c a * c b * W_site k a b - c a * c b * W_approx k a b) atTop (nhds 0) := fun a b => by
      have h0 := (E.lat_reflect_shift_zero (len a) (len b) (ops a) (ops b) (xs a) (xs b)
        (YMSpec.V3Content.append_reflect_injective (xs a) (xs b) (hInj a) (hPos a) (hInj b) (hPos b))).const_mul (-(c a * c b))
      rw [mul_zero] at h0; refine Tendsto.congr (fun k => ?_) h0
      have hEq : @wilsonExpectation N (2 * E.M_k k) ⟨(even_pos (E.M_pos k)).ne'⟩ (E.β_k k) (fun U =>
          (∏ i : Fin (len a), E.latObs k (E.obsReflect (ops a i)) (continuumToLattice (2 * E.M_k k) (E.a_k k) (timeReflect (xs a i))) U) *
          (∏ j : Fin (len b), E.latObs k (ops b j) (continuumToLattice (2 * E.M_k k) (E.a_k k) (xs b j)) U)) = W_approx k a b :=
        congrArg (@wilsonExpectation N (2 * E.M_k k) ⟨(even_pos (E.M_pos k)).ne'⟩ (E.β_k k))
          (funext fun U => by simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, Function.comp_apply])
      dsimp only [W_site, G]; rw [hEq]; ring
    have hInner : ∀ a : Fin m, Tendsto (fun k => ∑ b : Fin m,
        (c a * c b * W_site k a b - c a * c b * W_approx k a b)) atTop (nhds 0) := fun a => by
      have h := tendsto_finsetSum Finset.univ fun b _ => hTerm a b; rwa [Finset.sum_const_zero] at h
    have hOuter := tendsto_finsetSum Finset.univ fun a _ => hInner a; rwa [Finset.sum_const_zero] at hOuter
  · have hEvPos : ∀ᶠ k in atTop, ∀ (a : Fin m) (i : Fin (len a)),
        SupportedOnPosHalf (E.latObs k (ops a i) (continuumToLattice (2 * E.M_k k) (E.a_k k) (xs a i))) := by
      have : ∀ k, NeZero (E.M_k k) := fun k => ⟨(E.M_pos k).ne'⟩
      exact eventually_all.mpr fun a => eventually_all.mpr fun i =>
        eventually_latObs_supportedOnPosHalf E.M_k E.a_k E.a_pos E.a_tendsto_zero E.phys_vol_tendsto_top
          E.latObs E.stencilRadius E.stencil_phys_zero E.latObs_local (ops a i) (xs a i) (hPos a i)
    refine hEvPos.mono fun k hk => ?_; have : NeZero (E.M_k k) := ⟨(E.M_pos k).ne'⟩
    have hGram := wilsonExpectation_siteReflection_gram_nonneg N (E.M_k k) (E.β_k k) m c (G k)
      (fun a => continuous_finsetProd Finset.univ fun i _ => E.latObs_continuous k (ops a i) _)
      (fun a U U' hUU' => Finset.prod_congr rfl fun i _ => hk a i U U' hUU')
    have hSplit : (∑ a : Fin m, ∑ b : Fin m, c a * c b * W_site k a b) =
        (∑ a : Fin m, ∑ b : Fin m, c a * c b * W_approx k a b) +
        ∑ a : Fin m, ∑ b : Fin m, (c a * c b * W_site k a b - c a * c b * W_approx k a b) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
    linarith [hGram, hSplit]

/-- Constructs `YMSpec.ContinuumSchwingerData N` from `EvenContinuumSchwingerData N`. -/
def EvenContinuumSchwingerData.toContinuumSchwingerData {N : ℕ}
    (E : EvenContinuumSchwingerData N) : YMSpec.ContinuumSchwingerData N where
  Obs := E.Obs; obsReflect := E.obsReflect; obsReflect_involutive := E.obsReflect_involutive
  obsRotate := E.obsRotate; obsRotate_one := E.obsRotate_one; obsRotate_mul := E.obsRotate_mul
  actionObs := E.actionObs; actionObs_reflect := E.actionObs_reflect; actionObs_rotate := E.actionObs_rotate
  L_k := E.L_k; a_k := E.a_k; β_k := E.β_k; L_pos := E.L_pos; a_pos := E.a_pos; a_tendsto_zero := E.a_tendsto_zero
  phys_vol_tendsto_top := E.phys_vol_tendsto_top; beta_tendsto_top := E.beta_tendsto_top; latObs := E.latObs
  latObs_continuous := E.latObs_continuous; z_k := E.z_k; z_pos := E.z_pos; c_k := E.c_k
  actionObs_latObs := E.actionObs_latObs; stencilRadius := E.stencilRadius; stencil_phys_zero := E.stencil_phys_zero
  latObs_gauge_invariant := E.latObs_gauge_invariant; latObs_trans_covariant := E.latObs_trans_covariant
  latObs_local := E.latObs_local; r_step := E.r_step; r_nonneg := E.r_nonneg; r_lt_one := E.r_lt_one
  dyadic_step_bound := E.dyadic_step_bound; lat_os0_bound := E.lat_os0_bound
  lat_iso4_restoration := E.lat_iso4_restoration; lat_reflection_positivity := E.lat_reflection_positivity
  Δ := E.Δ; Δ_pos := E.Δ_pos; lat_exponential_clustering := E.lat_exponential_clustering
  c0 := E.c0; c0_pos := E.c0_pos; u0 := E.u0; u0_pos := E.u0_pos; lat_nonGaussian_actionObs := E.lat_nonGaussian_actionObs

private lemma append_reflect_elim0_injective {n : ℕ} {xs : Fin n → Spacetime4D} (hxs : Function.Injective xs) :
    Function.Injective (Fin.append (timeReflect ∘ xs) (Fin.elim0 : Fin 0 → Spacetime4D)) := by
  have hReflInj : Function.Injective (timeReflect ∘ xs) := fun _ _ hij =>
    hxs (by simpa [Function.comp_apply, YMSpec.V3Content.timeReflect_timeReflect] using congrArg timeReflect hij)
  rw [Fin.append_elim0]; exact hReflInj.comp (finCongr (Nat.add_zero n)).injective

private lemma expect_mul_prod_zero {N L : ℕ} [NeZero L] (β : ℝ)
    (F : LatticeConfig N L → ℝ) (G : Fin 0 → LatticeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => F U * ∏ j : Fin 0, G j U) = wilsonExpectation N L β F :=
  congrArg (wilsonExpectation N L β) (funext fun U => by rw [Fin.prod_univ_zero, mul_one])

/-- Open `n`-point (`r₂ = 0`) reflection-shift slice of `E.lat_reflect_shift_zero` (`B-2`: equivalent to `OSReflectionInvariant`). -/
theorem EvenContinuumSchwingerData.lat_reflect_shift_single {N : ℕ} (E : EvenContinuumSchwingerData N)
    (n : ℕ) (ops : Fin n → E.Obs) (xs : Fin n → Spacetime4D) (hxs : Function.Injective xs) :
    Tendsto (fun k =>
      @wilsonExpectation N (2 * E.M_k k) ⟨(even_pos (E.M_pos k)).ne'⟩ (E.β_k k)
        (fun U => ∏ i : Fin n, E.latObs k (E.obsReflect (ops i)) (continuumToLattice (2 * E.M_k k) (E.a_k k) (timeReflect (xs i))) U) -
      @wilsonExpectation N (2 * E.M_k k) ⟨(even_pos (E.M_pos k)).ne'⟩ (E.β_k k)
        (fun U => ∏ i : Fin n, E.latObs k (ops i) (continuumToLattice (2 * E.M_k k) (E.a_k k) (xs i)) (siteReflectConfig U)))
      atTop (nhds 0) :=
  Tendsto.congr (fun k => by
    have : NeZero (2 * E.M_k k) := ⟨(even_pos (E.M_pos k)).ne'⟩
    let f0 : Fin 0 → LatticeConfig N (2 * E.M_k k) → ℝ :=
      fun j U => E.latObs k (Fin.elim0 j) (continuumToLattice (2 * E.M_k k) (E.a_k k) (Fin.elim0 j)) U
    exact congrArg₂ (fun x y : ℝ => x - y)
      (expect_mul_prod_zero (E.β_k k)
        (fun U => ∏ i : Fin n, E.latObs k (E.obsReflect (ops i)) (continuumToLattice (2 * E.M_k k) (E.a_k k) (timeReflect (xs i))) U) f0)
      (expect_mul_prod_zero (E.β_k k)
        (fun U => ∏ i : Fin n, E.latObs k (ops i) (continuumToLattice (2 * E.M_k k) (E.a_k k) (xs i)) (siteReflectConfig U)) f0))
    (E.lat_reflect_shift_zero n 0 ops Fin.elim0 xs Fin.elim0 (append_reflect_elim0_injective hxs))

/-- Derives `OSReflectionInvariant` from `wilsonExpectation_siteReflect` and the open `r₂ = 0` slice
`E.lat_reflect_shift_single` (`B-2`: equivalent to that slice per `OSRegularDischarge.continuum_reflect_shift_single_iff_osReflectionInvariant`). -/
theorem EvenContinuumSchwingerData.osReflectionInvariant {N : ℕ}
    (E : EvenContinuumSchwingerData N) (hN : IsNonAbelianSUN N) :
    OSReflectionInvariant (E.toContinuumSchwingerData.toEuclideanOSPackage hN) := by
  intro n ops xs hxs
  have hInjR : Function.Injective (timeReflect ∘ xs) := fun _ _ hij =>
    hxs (by simpa [Function.comp_apply, YMSpec.V3Content.timeReflect_timeReflect] using congrArg timeReflect hij)
  have hDiffZero : Tendsto (fun k =>
      E.toContinuumSchwingerData.schwingerLat k n (E.obsReflect ∘ ops) (timeReflect ∘ xs) -
      E.toContinuumSchwingerData.schwingerLat k n ops xs) atTop (nhds 0) :=
    Tendsto.congr (fun k => congrArg
      (E.toContinuumSchwingerData.schwingerLat k n (E.obsReflect ∘ ops) (timeReflect ∘ xs) - ·)
      (@wilsonExpectation_siteReflect N (2 * E.M_k k) ⟨(even_pos (E.M_pos k)).ne'⟩ (E.β_k k)
        (fun U => ∏ i : Fin n, E.latObs k (ops i) (continuumToLattice (2 * E.M_k k) (E.a_k k) (xs i)) U)))
      (E.lat_reflect_shift_single n ops xs hxs)
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((E.toContinuumSchwingerData.schwinger_tendsto n (E.obsReflect ∘ ops) (timeReflect ∘ xs) hInjR).sub
      (E.toContinuumSchwingerData.schwinger_tendsto n ops xs hxs)) hDiffZero)

/-- Even-schedule `SU(N)` (`N ≥ 2`) reduction (`OS2` discharged; `OSReflectionInvariant` open via `E.lat_reflect_shift_zero`). -/
theorem clay_sun_of_even_continuum_literature_and_schedule {N : ℕ} (hN : IsNonAbelianSUN N)
    (E : EvenContinuumSchwingerData N)
    (hCompat : OSReflectRotateCompatible (E.toContinuumSchwingerData.toEuclideanOSPackage hN))
    (hReg : OSRegular (E.toContinuumSchwingerData.toEuclideanOSPackage hN)) (lit : OpenLiteratureStatements)
    (hSched : ScheduleOneSidedRPDecay (E.toContinuumSchwingerData.toEuclideanOSPackage hN) E.toContinuumSchwingerData.Δ) :
    ClayYangMillsSUN N :=
  clay_sun_of_continuum_literature_and_schedule hN E.toContinuumSchwingerData lit (E.osReflectionInvariant hN) hCompat hReg hSched

/-- **`SU(2)` Even-Schedule Open-Surface Reduction (`[AUTHOR: Antigravity — pending Claude 3-Lens review]`,
`clay_complete = false`, `0` Clay seams `PROVED`):** discharges `lat_reflection_positivity` (`OS2` positivity) from
`wilsonExpectation_siteReflection_gram_nonneg`, while re-expressing `OSReflectionInvariant` at lattice level as the
`r₂ = 0` slice of open `E.lat_reflect_shift_zero` (`B-2`/`B-3`; see `OSRegularDischarge` and `SeparatedReflectShift`). -/
theorem clay_su2_of_even_continuum_literature_and_schedule
    (E : EvenContinuumSchwingerData 2)
    (hCompat : OSReflectRotateCompatible (E.toContinuumSchwingerData.toEuclideanOSPackage YMSpec.isNonAbelianSU2))
    (hReg : OSRegular (E.toContinuumSchwingerData.toEuclideanOSPackage YMSpec.isNonAbelianSU2))
    (lit : OpenLiteratureStatements)
    (hSched : ScheduleOneSidedRPDecay (E.toContinuumSchwingerData.toEuclideanOSPackage YMSpec.isNonAbelianSU2)
      E.toContinuumSchwingerData.Δ) : ClayYangMillsSU2 :=
  clay_sun_of_even_continuum_literature_and_schedule YMSpec.isNonAbelianSU2 E hCompat hReg lit hSched

end YMCentre.Reflection
end
