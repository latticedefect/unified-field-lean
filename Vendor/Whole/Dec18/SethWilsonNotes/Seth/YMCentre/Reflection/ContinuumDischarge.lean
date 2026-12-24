import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Reflection.Positivity
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Literature.OpenLiterature

/-! # Continuum Reflection Shift Reduction & `OS2` Positivity Discharge (`YMCentre/Reflection/ContinuumDischarge.lean`)
**Status:** `[AUTHOR: Antigravity — pending Claude 3-Lens review]` (`clay_complete = false`, `0` Clay seams `PROVED`).
Connects `YMCentre.Reflection` (`Symmetry`, `Positivity`) to `StatementsV3` / `OpenLiterature`:
1. `wilsonExpectation_rp_cauchy_schwarz`: finite-lattice reflection-positivity Cauchy–Schwarz.
2. `osReflectionInvariant_of_siteReflect_tendsto`: reduces `YMCentre.Literature.OSReflectionInvariant os`
   to `o(1)` reflection-shift matching `hShift` (equivalent to `OSReflectionInvariant` on
   `ContinuumSchwingerData` per `OSRegularDischarge.continuum_reflect_shift_single_iff_osReflectionInvariant`, `B-2`).
   - **WARNING / VACUOUS FOR `N ≥ 2` (`B-1` / `B-4`, `C-1`):** `osReflectionInvariant_of_discretization_shift` is
     retained solely for `#print axioms` compatibility; its premise `hCov` is refuted for every
     `os : EuclideanOSPackage 2` in `OSRegularDischarge.osReflectionInvariant_hCov_unsatisfiable` because of the
     `-e_0` temporal plaquette shift (`ActionObsShift.localWilsonDensity_siteReflect_diff`). Use
     `osReflectionInvariant_of_siteReflect_tendsto` (and `SeparatedReflectShift`) instead.
3. `latObs_supportedOnPosHalf_of_bounds`, `eventually_latObs_supportedOnPosHalf`, and
   `os2_of_even_schedule_siteReflection`: automatic eventual `SupportedOnPosHalf` and `OS2` positivity discharge. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace YMCentre.Reflection
open StatementsV3 MeasureTheory Filter

/-- Finite-lattice reflection-positivity Cauchy–Schwarz inequality on `(ℤ / 2Mℤ)^4`. -/
theorem wilsonExpectation_rp_cauchy_schwarz (N M : ℕ) [NeZero M] (β : ℝ)
    (F G : LatticeConfig N (2 * M) → ℝ) (hF : Continuous F) (hG : Continuous G)
    (hf : SupportedOnPosHalf F) (hg : SupportedOnPosHalf G) :
    wilsonExpectation N (2 * M) β (fun U => F (siteReflectConfig U) * G U) ^ 2 ≤
      wilsonExpectation N (2 * M) β (fun U => F (siteReflectConfig U) * F U) *
        wilsonExpectation N (2 * M) β (fun U => G (siteReflectConfig U) * G U) := by
  let A := wilsonExpectation N (2 * M) β (fun U => F (siteReflectConfig U) * F U)
  let B := wilsonExpectation N (2 * M) β (fun U => F (siteReflectConfig U) * G U)
  let C := wilsonExpectation N (2 * M) β (fun U => G (siteReflectConfig U) * G U)
  have hSymm : wilsonExpectation N (2 * M) β (fun U => G (siteReflectConfig U) * F U) = B := by
    dsimp only [B]; unfold wilsonExpectation
    rw [wilsonIntegral_siteReflect_mul_eq N M β G F hG hF hg hf,
      wilsonIntegral_siteReflect_mul_eq N M β F G hF hG hf hg]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have hQuad : ∀ t : ℝ, 0 ≤ A + 2 * B * t + C * t ^ 2 := fun t => by
    have h0 := wilsonExpectation_siteReflection_gram_nonneg N M β 2
      (fun a => if a = 0 then 1 else t) (fun a => if a = 0 then F else G)
      (fun a => by by_cases h : a = 0 <;> simp [h, hF, hG])
      (fun a => by by_cases h : a = 0 <;> simp [h, hf, hg])
    simp only [Fin.sum_univ_two] at h0; dsimp at h0; rw [hSymm] at h0
    exact h0.trans_eq (by dsimp only [A, B, C]; ring)
  have hC_nn : 0 ≤ C := wilsonExpectation_siteReflection_nonneg N M β G hG hg
  change B ^ 2 ≤ A * C
  by_cases hC : C = 0
  · by_cases hB : B = 0
    · rw [hB, hC]; norm_num
    · exfalso; have ht := hQuad (-(A + 1) / (2 * B))
      have hCancel : 2 * B * (-(A + 1) / (2 * B)) = -(A + 1) := mul_div_cancel₀ (-(A + 1)) (mul_ne_zero two_ne_zero hB)
      simp only [hC, hCancel, zero_mul, add_zero] at ht; linarith
  · have ht := mul_nonneg (lt_of_le_of_ne hC_nn (Ne.symm hC)).le (hQuad (-B / C))
    have hId : C * (A + 2 * B * (-B / C) + C * (-B / C) ^ 2) = A * C - B ^ 2 := by
      calc C * (A + 2 * B * (-B / C) + C * (-B / C) ^ 2)
          = A * C + 2 * B * (C * (-B / C)) + (C * (-B / C)) ^ 2 := by ring
        _ = A * C - B ^ 2 := by rw [mul_div_cancel₀ (-B) hC]; ring
    rw [hId] at ht; exact sub_nonneg.mp ht

/-- Reduces `YMCentre.Literature.OSReflectionInvariant os` via `wilsonExpectation_siteReflect` to the
open reflection-shift condition `hShift` (equivalent to `OSReflectionInvariant` on `ContinuumSchwingerData`, `B-2`). -/
theorem osReflectionInvariant_of_siteReflect_tendsto {N : ℕ} (os : EuclideanOSPackage N)
    (hShift : ∀ (n : ℕ) (ops : Fin n → os.Obs) (xs : Fin n → Spacetime4D), Function.Injective xs →
      Tendsto (fun k =>
        @wilsonExpectation N (os.L_k k) ⟨(os.L_pos k).ne'⟩ (os.β_k k)
          (fun U => ∏ i : Fin n, os.latObs k (os.obsReflect (ops i))
            (continuumToLattice (os.L_k k) (os.a_k k) (timeReflect (xs i))) U) -
        @wilsonExpectation N (os.L_k k) ⟨(os.L_pos k).ne'⟩ (os.β_k k)
          (fun U => ∏ i : Fin n, os.latObs k (ops i)
            (continuumToLattice (os.L_k k) (os.a_k k) (xs i)) (siteReflectConfig U)))
        atTop (nhds 0)) :
    YMCentre.Literature.OSReflectionInvariant os := by
  intro n ops xs hxs
  have hInjR : Function.Injective (timeReflect ∘ xs) := fun _ _ hij =>
    hxs (by simpa [Function.comp_apply, YMSpec.V3Content.timeReflect_timeReflect] using congrArg timeReflect hij)
  have h1 := os.schwinger_from_wilson n (os.obsReflect ∘ ops) (timeReflect ∘ xs) hInjR
  have h2 := os.schwinger_from_wilson n ops xs hxs
  have hSiteEq : ∀ k : ℕ,
      @wilsonExpectation N (os.L_k k) ⟨(os.L_pos k).ne'⟩ (os.β_k k)
        (fun U => ∏ i : Fin n, os.latObs k (ops i) (continuumToLattice (os.L_k k) (os.a_k k) (xs i)) (siteReflectConfig U)) =
      @wilsonExpectation N (os.L_k k) ⟨(os.L_pos k).ne'⟩ (os.β_k k)
        (fun U => ∏ i : Fin n, os.latObs k (ops i) (continuumToLattice (os.L_k k) (os.a_k k) (xs i)) U) :=
    fun k => @wilsonExpectation_siteReflect N (os.L_k k) ⟨(os.L_pos k).ne'⟩ (os.β_k k)
      (fun U => ∏ i : Fin n, os.latObs k (ops i) (continuumToLattice (os.L_k k) (os.a_k k) (xs i)) U)
  exact sub_eq_zero.mp (tendsto_nhds_unique (h1.sub h2) (by simpa only [hSiteEq, Function.comp_apply] using hShift n ops xs hxs))

/-- **WARNING / VACUOUS FOR `N ≥ 2` (`B-1` / `B-4`, `C-1`; retained for compatibility only):**
Its premise `hCov` is refuted for every `os : EuclideanOSPackage 2` in
`OSRegularDischarge.osReflectionInvariant_hCov_unsatisfiable` because of the `-e_0` temporal plaquette
shift (`ActionObsShift.localWilsonDensity_siteReflect_diff`); use `osReflectionInvariant_of_siteReflect_tendsto` instead. -/
theorem osReflectionInvariant_of_discretization_shift {N : ℕ} (os : EuclideanOSPackage N)
    (hCov : ∀ (k : ℕ) (O : os.Obs) (y : LatticeSite (os.L_k k)) (U : LatticeConfig N (os.L_k k)),
      os.latObs k (os.obsReflect O) (siteReflectSite y) U = os.latObs k O y (siteReflectConfig U))
    (hDisc : ∀ (n : ℕ) (ops : Fin n → os.Obs) (xs : Fin n → Spacetime4D), Function.Injective xs →
      Tendsto (fun k =>
        @wilsonExpectation N (os.L_k k) ⟨(os.L_pos k).ne'⟩ (os.β_k k)
          (fun U => ∏ i : Fin n, os.latObs k (os.obsReflect (ops i))
            (continuumToLattice (os.L_k k) (os.a_k k) (timeReflect (xs i))) U) -
        @wilsonExpectation N (os.L_k k) ⟨(os.L_pos k).ne'⟩ (os.β_k k)
          (fun U => ∏ i : Fin n, os.latObs k (os.obsReflect (ops i))
            (siteReflectSite (continuumToLattice (os.L_k k) (os.a_k k) (xs i))) U))
        atTop (nhds 0)) :
    YMCentre.Literature.OSReflectionInvariant os :=
  osReflectionInvariant_of_siteReflect_tendsto os fun n ops xs hxs => by simpa only [hCov] using hDisc n ops xs hxs

/-- Local stencil observables at positive Euclidean time lie strictly inside `PosLinks` (`isNegLink = false`)
whenever `((R + 1) * a ≤ x_0)` and `(x_0 + R * a < M * a)`. -/
theorem latObs_supportedOnPosHalf_of_bounds {N M : ℕ} [NeZero M] {Obs : Type}
    (O : Obs) (R : ℕ) (a : ℝ) (ha : 0 < a) (x : Spacetime4D)
    (latObsSite : Obs → LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ)
    (hLocal : ∀ (y : LatticeSite (2 * M)) (U U' : LatticeConfig N (2 * M)),
      (∀ z μ, WithinLatticeStencil R y z → U z μ = U' z μ) → latObsSite O y U = latObsSite O y U')
    (hLo : ((R : ℝ) + 1) * a ≤ x 0) (hHi : x 0 + (R : ℝ) * a < (M : ℝ) * a) :
    SupportedOnPosHalf (latObsSite O (continuumToLattice (2 * M) a x)) := by
  intro U U' hEq; refine hLocal _ U U' fun z μ ⟨δ, hδ, hz⟩ => hEq z μ ?_; subst hz
  let n : ℤ := Int.floor (x 0 / a)
  have : (R : ℤ) + 1 ≤ n := Int.le_floor.mpr (by rw [le_div_iff₀ ha]; push_cast; exact hLo)
  have : n + (R : ℤ) < (M : ℤ) := by
    rw [← lt_sub_iff_add_lt, Int.floor_lt, div_lt_iff₀ ha]; push_cast; rw [sub_mul]; linarith [hHi]
  have := abs_le.mp (hδ 0); let q : ℕ := (n + δ 0).toNat
  have hq_cast : (q : ℤ) = n + δ 0 := Int.toNat_of_nonneg (by omega)
  have : 0 < q ∧ q < M := by omega
  have hz0 : (continuumToLattice (2 * M) a x + fun ν => (δ ν : ZMod (2 * M))) 0 = (q : ZMod (2 * M)) := by
    change ((n : ZMod (2 * M)) + (δ 0 : ZMod (2 * M))) = (q : ZMod (2 * M))
    rw [← Int.cast_add, ← hq_cast, Int.cast_natCast]
  have hval : ((continuumToLattice (2 * M) a x + fun ν => (δ ν : ZMod (2 * M))) 0).val = q := by
    rw [hz0, ZMod.val_natCast_of_lt (by omega : q < 2 * M)]
  rw [isNegLink]; dsimp only; rw [hval]
  by_cases hμ : μ = 0 <;> [rw [if_pos hμ, decide_eq_false_iff_not]; rw [if_neg hμ, decide_eq_false_iff_not]] <;> omega

private lemma eventually_schedule_bounds (L_k M_k : ℕ → ℕ) (a_k : ℕ → ℝ) (hEven : ∀ k, L_k k = 2 * M_k k)
    (ha_zero : Tendsto a_k atTop (nhds 0)) (hvol_top : Tendsto (fun k => (L_k k : ℝ) * a_k k) atTop atTop)
    (R_k : ℕ → ℕ) (hR_zero : Tendsto (fun k => (R_k k : ℝ) * a_k k) atTop (nhds 0))
    (x : Spacetime4D) (hx : 0 < x 0) :
    ∀ᶠ k in atTop, ((R_k k : ℝ) + 1) * a_k k ≤ x 0 ∧ x 0 + (R_k k : ℝ) * a_k k < (M_k k : ℝ) * a_k k := by
  have hLo := (hR_zero.add ha_zero).eventually (gt_mem_nhds (by linarith [hx] : (0 : ℝ) + 0 < x 0))
  have hR := hR_zero.eventually (gt_mem_nhds zero_lt_one)
  have hV := hvol_top.eventually (eventually_gt_atTop (2 * (x 0 + 1)))
  refine (hLo.and (hR.and hV)).mono fun k ⟨hkLo, hkR, hkV⟩ => ⟨by rw [add_one_mul]; exact hkLo.le, ?_⟩
  have hLM : (L_k k : ℝ) * a_k k = 2 * ((M_k k : ℝ) * a_k k) := by rw [hEven k]; push_cast; ring
  linarith [hkR, hkV, hLM]

/-- Automatic eventual `SupportedOnPosHalf` for any positive-time point `0 < x 0` once
`a_k → 0`, `(2 * M_k) * a_k → ∞`, and `stencilRadius k O * a_k → 0`. -/
theorem eventually_latObs_supportedOnPosHalf {N : ℕ} {Obs : Type}
    (M_k : ℕ → ℕ) [∀ k, NeZero (M_k k)] (a_k : ℕ → ℝ) (ha_pos : ∀ k, 0 < a_k k)
    (ha_zero : Tendsto a_k atTop (nhds 0))
    (hvol_top : Tendsto (fun k => ((2 * M_k k : ℕ) : ℝ) * a_k k) atTop atTop)
    (latObs : (k : ℕ) → Obs → LatticeSite (2 * M_k k) → LatticeConfig N (2 * M_k k) → ℝ)
    (stencilRadius : ℕ → Obs → ℕ)
    (hstencil_zero : ∀ O, Tendsto (fun k => (stencilRadius k O : ℝ) * a_k k) atTop (nhds 0))
    (hLocal : ∀ k O y U U', (∀ z μ, WithinLatticeStencil (stencilRadius k O) y z → U z μ = U' z μ) →
      latObs k O y U = latObs k O y U')
    (O : Obs) (x : Spacetime4D) (hx : 0 < x 0) :
    ∀ᶠ k in atTop, SupportedOnPosHalf (latObs k O (continuumToLattice (2 * M_k k) (a_k k) x)) :=
  (eventually_schedule_bounds (fun k => 2 * M_k k) M_k a_k (fun _ => rfl) ha_zero hvol_top
    (fun k => stencilRadius k O) (hstencil_zero O) x hx).mono fun k ⟨hLo, hHi⟩ =>
    latObs_supportedOnPosHalf_of_bounds O (stencilRadius k O) (a_k k) (ha_pos k) x (latObs k) (hLocal k O) hLo hHi

private lemma stage_gram_nonneg_of_even {N : ℕ} {Obs : Type}
    (L M : ℕ) (hL_pos : 0 < L) (hEven : L = 2 * M) (a β : ℝ) (ha : 0 < a)
    (latObsSite : Obs → LatticeSite L → LatticeConfig N L → ℝ)
    (hCont : ∀ O y, Continuous (latObsSite O y)) (R_op : Obs → ℕ)
    (hLocal : ∀ O y U U', (∀ z μ, WithinLatticeStencil (R_op O) y z → U z μ = U' z μ) →
      latObsSite O y U = latObsSite O y U')
    {m : ℕ} (c : Fin m → ℝ) (len : Fin m → ℕ)
    (ops : (b : Fin m) → Fin (len b) → Obs) (xs : (b : Fin m) → Fin (len b) → Spacetime4D)
    (hBounds : ∀ b i, ((R_op (ops b i) : ℝ) + 1) * a ≤ xs b i 0 ∧
      xs b i 0 + (R_op (ops b i) : ℝ) * a < (M : ℝ) * a) :
    0 ≤ ∑ b₁ : Fin m, ∑ b₂ : Fin m, c b₁ * c b₂ *
      @wilsonExpectation N L ⟨hL_pos.ne'⟩ β (fun U =>
        (∏ i : Fin (len b₁), latObsSite (ops b₁ i) (continuumToLattice L a (xs b₁ i)) (siteReflectConfig U)) *
        (∏ j : Fin (len b₂), latObsSite (ops b₂ j) (continuumToLattice L a (xs b₂ j)) U)) := by
  have : NeZero M := ⟨by omega⟩; subst hEven
  exact wilsonExpectation_siteReflection_gram_nonneg N M β m c
    (fun b U => ∏ i : Fin (len b), latObsSite (ops b i) (continuumToLattice (2 * M) a (xs b i)) U)
    (fun _ => continuous_finsetProd Finset.univ fun _ _ => hCont _ _)
    (fun b U U' hUU' => Finset.prod_congr rfl fun i _ =>
      latObs_supportedOnPosHalf_of_bounds (ops b i) (R_op (ops b i)) a ha (xs b i) latObsSite
        (hLocal (ops b i)) (hBounds b i).1 (hBounds b i).2 U U' hUU')

/-- **Automatic continuum `OS2` positivity discharge on even torus schedules (`L_k k = 2 * M_k k`):**
Stated over pre-`OS2` schedule/locality/convergence premises (zero circularity with `EuclideanOSPackage`),
proving full `m × m` quadratic-form reflection positivity via `le_of_tendsto`. -/
theorem os2_of_even_schedule_siteReflection {N : ℕ} {Obs : Type} (obsReflect : Obs → Obs)
    (schwingerN : (n : ℕ) → (Fin n → Obs) → (Fin n → Spacetime4D) → ℝ)
    (L_k M_k : ℕ → ℕ) (a_k β_k : ℕ → ℝ)
    (hL_pos : ∀ k, 0 < L_k k) (hEven : ∀ k, L_k k = 2 * M_k k) (ha_pos : ∀ k, 0 < a_k k)
    (ha_zero : Tendsto a_k atTop (nhds 0)) (hvol_top : Tendsto (fun k => (L_k k : ℝ) * a_k k) atTop atTop)
    (latObs : (k : ℕ) → Obs → LatticeSite (L_k k) → LatticeConfig N (L_k k) → ℝ)
    (hCont : ∀ k O y, Continuous (latObs k O y)) (stencilRadius : ℕ → Obs → ℕ)
    (hstencil_zero : ∀ O, Tendsto (fun k => (stencilRadius k O : ℝ) * a_k k) atTop (nhds 0))
    (hLocal : ∀ k O y U U', (∀ z μ, WithinLatticeStencil (stencilRadius k O) y z → U z μ = U' z μ) →
      latObs k O y U = latObs k O y U')
    (hConv : ∀ (n : ℕ) (ops : Fin n → Obs) (xs : Fin n → Spacetime4D), Function.Injective xs →
      Tendsto (fun k => @wilsonExpectation N (L_k k) ⟨(hL_pos k).ne'⟩ (β_k k)
        (fun U => ∏ i : Fin n, latObs k (ops i) (continuumToLattice (L_k k) (a_k k) (xs i)) U))
        atTop (nhds (schwingerN n ops xs)))
    (hMatch : ∀ (r₁ r₂ : ℕ) (ops₁ : Fin r₁ → Obs) (ops₂ : Fin r₂ → Obs)
      (xs₁ : Fin r₁ → Spacetime4D) (xs₂ : Fin r₂ → Spacetime4D),
      Function.Injective xs₁ → (∀ i, 0 < xs₁ i 0) → Function.Injective xs₂ → (∀ j, 0 < xs₂ j 0) →
      Tendsto (fun k =>
        @wilsonExpectation N (L_k k) ⟨(hL_pos k).ne'⟩ (β_k k) (fun U =>
          (∏ i : Fin r₁, latObs k (obsReflect (ops₁ i)) (continuumToLattice (L_k k) (a_k k) (timeReflect (xs₁ i))) U) *
          (∏ j : Fin r₂, latObs k (ops₂ j) (continuumToLattice (L_k k) (a_k k) (xs₂ j)) U)) -
        @wilsonExpectation N (L_k k) ⟨(hL_pos k).ne'⟩ (β_k k) (fun U =>
          (∏ i : Fin r₁, latObs k (ops₁ i) (continuumToLattice (L_k k) (a_k k) (xs₁ i)) (siteReflectConfig U)) *
          (∏ j : Fin r₂, latObs k (ops₂ j) (continuumToLattice (L_k k) (a_k k) (xs₂ j)) U)))
        atTop (nhds 0)) :
    ∀ (m : ℕ) (c : Fin m → ℝ) (len : Fin m → ℕ)
      (ops : (a : Fin m) → Fin (len a) → Obs) (xs : (a : Fin m) → Fin (len a) → Spacetime4D),
      (∀ a, Function.Injective (xs a)) → (∀ a i, 0 < xs a i 0) →
      0 ≤ ∑ a : Fin m, ∑ b : Fin m, c a * c b *
        schwingerN (len a + len b) (Fin.append (obsReflect ∘ ops a) (ops b)) (Fin.append (timeReflect ∘ xs a) (xs b)) := by
  intro m c len ops xs hInj hPos
  have hEvNonneg := (eventually_all.mpr fun b => eventually_all.mpr fun i =>
    eventually_schedule_bounds L_k M_k a_k hEven ha_zero hvol_top
      (fun k => stencilRadius k (ops b i)) (hstencil_zero (ops b i)) (xs b i) (hPos b i)).mono fun k hk =>
    stage_gram_nonneg_of_even (L_k k) (M_k k) (hL_pos k) (hEven k) (a_k k) (β_k k) (ha_pos k)
      (latObs k) (hCont k) (stencilRadius k) (hLocal k) c len ops xs hk
  have hEntryLim : ∀ a b : Fin m, Tendsto (fun k =>
      @wilsonExpectation N (L_k k) ⟨(hL_pos k).ne'⟩ (β_k k) (fun U =>
        (∏ i : Fin (len a), latObs k (ops a i) (continuumToLattice (L_k k) (a_k k) (xs a i)) (siteReflectConfig U)) *
        (∏ j : Fin (len b), latObs k (ops b j) (continuumToLattice (L_k k) (a_k k) (xs b j)) U)))
      atTop (nhds (schwingerN (len a + len b)
        (Fin.append (obsReflect ∘ ops a) (ops b)) (Fin.append (timeReflect ∘ xs a) (xs b)))) := fun a b => by
    have hC := hConv (len a + len b) (Fin.append (obsReflect ∘ ops a) (ops b)) (Fin.append (timeReflect ∘ xs a) (xs b))
      (YMSpec.V3Content.append_reflect_injective (xs a) (xs b) (hInj a) (hPos a) (hInj b) (hPos b))
    rw [← sub_zero (schwingerN _ _ _)]
    refine Tendsto.congr (fun _ => (fun {x y z : ℝ} (h : x = y) => (by rw [h, sub_sub_cancel] : x - (y - z) = z)) ?_)
      (hC.sub (hMatch (len a) (len b) (ops a) (ops b) (xs a) (xs b) (hInj a) (hPos a) (hInj b) (hPos b)))
    congr 1; funext U; simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, Function.comp_apply]
  have hSumLim := tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ fun b _ =>
    (tendsto_const_nhds (x := c a * c b)).mul (hEntryLim a b)
  exact sub_nonpos.mp (le_of_tendsto ((tendsto_const_nhds (x := (0 : ℝ))).sub hSumLim)
    (hEvNonneg.mono fun _ hk => sub_nonpos.mpr hk))

end YMCentre.Reflection
end
