import Vendor.Whole.Dec23.RotorLeeYang.SphereChart
import Vendor.Whole.Dec23.RotorLeeYang.HeckeRotor

/-!
# The mean over the sphere and the spectrum of its Laplacian

* `integral_isometry`: the uniform measure `rotorMeasure` is invariant under linear isometries.
* `mean_lap`: the mean of `lap F` over the sphere is zero (a second derivative along rotations).
* `spectral`: a homogeneous polynomial of degree `k` is `∑ X₀^{k-j} e_j` with `e_j` homogeneous of degree `j` and
  `lap e_j = -j (j + m) e_j`.

Why it is here: as `t → ∞` the heat flow of `F` tends to its mean, and when that is zero, after rescaling, to the linear part
`e₁`; these are the two statements behind the limit.
-/

set_option autoImplicit false

namespace RH.RotorLeeYang

open MvPolynomial Filter Topology MeasureTheory
open scoped Pointwise

variable {m : ℕ}

/-! ## Invariance of the uniform measure -/

/-- A linear isometry on the unit sphere. -/
noncomputable def sphereMap (U : EuclideanSpace ℝ (Fin (m + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 2))) (s : Rotor m) : Rotor m :=
  ⟨U s, by rw [mem_sphere_zero_iff_norm, U.norm_map]; exact mem_sphere_zero_iff_norm.1 s.2⟩

theorem continuous_sphereMap (U : EuclideanSpace ℝ (Fin (m + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 2))) :
    Continuous (sphereMap (m := m) U) := (U.continuous.comp continuous_subtype_val).subtype_mk _

theorem map_sphereMap (U : EuclideanSpace ℝ (Fin (m + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 2))) :
    (rotorMeasure m).map (sphereMap U) = rotorMeasure m := by
  have hmeas := (continuous_sphereMap U).measurable
  have h : ((volume : Measure (EuclideanSpace ℝ (Fin (m + 2)))).toSphere).map (sphereMap U)
      = (volume : Measure (EuclideanSpace ℝ (Fin (m + 2)))).toSphere := by
    ext A hA
    rw [Measure.map_apply hmeas hA, Measure.toSphere_apply' _ (hmeas hA), Measure.toSphere_apply' _ hA]
    congr 1
    have hset : Set.Ioo (0 : ℝ) 1 • ((↑) '' (sphereMap U ⁻¹' A) : Set (EuclideanSpace ℝ (Fin (m + 2))))
        = U ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((↑) '' A : Set (EuclideanSpace ℝ (Fin (m + 2))))) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_smul, Set.mem_image]
      constructor
      · rintro ⟨r, hr, _, ⟨s, hs, rfl⟩, rfl⟩
        exact ⟨r, hr, _, ⟨sphereMap U s, hs, rfl⟩, by rw [map_smul]; rfl⟩
      · rintro ⟨r, hr, _, ⟨s, hs, rfl⟩, hx⟩
        refine ⟨r, hr, _, ⟨sphereMap U.symm s, ?_, rfl⟩, ?_⟩
        · have : sphereMap U (sphereMap U.symm s) = s := Subtype.ext (U.apply_symm_apply _)
          simpa [this] using hs
        · apply U.injective
          rw [map_smul, ← hx]; congr 1; exact U.apply_symm_apply _
    rw [hset]
    exact (U.measurePreserving.measure_preimage_equiv (f := U.toMeasurableEquiv) _)
  rw [rotorMeasure, Measure.map_smul, h]

instance : IsProbabilityMeasure (rotorMeasure m) := by
  constructor
  have h1 : (volume : Measure (EuclideanSpace ℝ (Fin (m + 2)))).toSphere Set.univ ≠ 0 := by
    rw [Ne, Measure.measure_univ_eq_zero]; exact Measure.toSphere_ne_zero _
  rw [rotorMeasure, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h1 (measure_ne_top _ _)

theorem integral_isometry (U : EuclideanSpace ℝ (Fin (m + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 2))) {f : Rotor m → ℂ}
    (hf : Continuous f) : ∫ s, f (sphereMap U s) ∂rotorMeasure m = ∫ s, f s ∂rotorMeasure m := by
  conv_rhs => rw [← map_sphereMap U]
  rw [integral_map (continuous_sphereMap U).aemeasurable hf.aestronglyMeasurable]

/-! ## The mean of the Laplacian -/

/-- The point `(1, s)` of the cone over a point of the real sphere. -/
noncomputable def one1 (s : Rotor m) : Idx m → ℂ := t0 + emb (spin s)

theorem continuous_spin : Continuous (spin : Rotor m → Fin (m + 2) → ℂ) := by
  refine continuous_pi fun j => Complex.continuous_ofReal.comp ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val

theorem continuous_one1 : Continuous (one1 : Rotor m → Idx m → ℂ) := by
  refine continuous_pi fun o => ?_
  rcases o with _ | j
  · simpa [one1] using continuous_const
  · have h : Continuous fun s : Rotor m => spin s j := (continuous_apply j).comp continuous_spin
    exact h.congr fun s => by simp [one1]

theorem spin_sq (s : Rotor m) : ∑ j, spin s j ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) (s : EuclideanSpace ℝ (Fin (m + 2)))
  rw [mem_sphere_zero_iff_norm.1 s.2] at h
  have : ∑ j, ((s : EuclideanSpace ℝ (Fin (m + 2))) j) ^ 2 = 1 := by simpa using h.symm
  simp only [spin]; exact_mod_cast this

/-- The mean of `F(1, s)` over the sphere. -/
noncomputable def mean (F : MvPolynomial (Idx m) ℂ) : ℂ := ∫ s, eval (one1 s) F ∂rotorMeasure m

theorem integrable_one1 {f : Rotor m → ℂ} (hf : Continuous f) : Integrable f (rotorMeasure m) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem continuous_eval_one1 (F : MvPolynomial (Idx m) ℂ) : Continuous fun s : Rotor m => eval (one1 s) F :=
  (MvPolynomial.continuous_eval F).comp continuous_one1

/-- The rotation with cosine `a` and sine `b` in the plane of the coordinates `i ≠ j`. -/
theorem exists_rotation {i j : Fin (m + 2)} (hij : i ≠ j) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ U : EuclideanSpace ℝ (Fin (m + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 2)), ∀ x k,
      U x k = x k + (if k = i then (a - 1) * x i - b * x j else 0) + (if k = j then b * x i + (a - 1) * x j else 0) := by
  let R : ℝ → (Fin (m + 2) → ℝ) →ₗ[ℝ] (Fin (m + 2) → ℝ) := fun b =>
    { toFun := fun x k => x k + (if k = i then (a - 1) * x i - b * x j else 0) + (if k = j then b * x i + (a - 1) * x j else 0)
      map_add' := fun x y => by funext k; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun a x => by funext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have hinv : ∀ b : ℝ, a ^ 2 + b ^ 2 = 1 → ∀ x, R (-b) (R b x) = x := by
    intro b hab x
    funext k
    simp only [R, LinearMap.coe_mk, AddHom.coe_mk, if_true, if_neg hij, if_neg hij.symm]
    by_cases hki : k = i
    · subst hki; simp only [if_true, if_neg hij]; linear_combination x k * hab
    · by_cases hkj : k = j
      · subst hkj; simp only [if_true, if_neg hij.symm]; linear_combination x k * hab
      · simp [hki, hkj]
  let E : (Fin (m + 2) → ℝ) ≃ₗ[ℝ] (Fin (m + 2) → ℝ) :=
    LinearEquiv.ofLinear (R b) (R (-b)) (LinearMap.ext fun x => by simpa using hinv (-b) (by rw [neg_sq]; exact hab) x)
      (LinearMap.ext fun x => hinv b hab x)
  let L : EuclideanSpace ℝ (Fin (m + 2)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 2)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (m + 2) → ℝ)).trans (E.trans (WithLp.linearEquiv 2 ℝ (Fin (m + 2) → ℝ)).symm)
  have hL : ∀ x k, L x k = x k + (if k = i then (a - 1) * x i - b * x j else 0)
      + (if k = j then b * x i + (a - 1) * x j else 0) := fun x k => rfl
  refine ⟨⟨L, fun x => ?_⟩, hL⟩
  have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, hL]
    have hsplit : ∀ f : Fin (m + 2) → ℝ, ∑ k, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := fun f => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
      ring
    rw [hsplit, hsplit fun k => x k ^ 2]
    congr 1
    · simp only [if_true, if_neg hij, if_neg hij.symm]; linear_combination (x i ^ 2 + x j ^ 2) * hab
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      simp [hk.1, hk.2.1]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Second-order expansions along the reals have unique coefficients. -/
theorem jet_unique_real {a b a' b' : ℂ} {r r' : ℝ → ℂ} (hr : ContinuousAt r 0) (hr' : ContinuousAt r' 0)
    (h : ∀ t : ℝ, a + t * b + (t : ℂ) ^ 2 * r t = a' + t * b' + (t : ℂ) ^ 2 * r' t) : r 0 = r' 0 := by
  have ha : a = a' := by simpa using h 0
  subst ha
  have hne : ∀ t : ℝ, t ≠ 0 → (t : ℂ) ≠ 0 := fun t ht => by exact_mod_cast ht
  have h1 : ∀ t : ℝ, t ≠ 0 → b + t * r t = b' + t * r' t := fun t ht =>
    mul_left_cancel₀ (hne t ht) (by linear_combination h t)
  have hid : ContinuousAt (fun t : ℝ => (t : ℂ)) 0 := Complex.continuous_ofReal.continuousAt
  have hb : b = b' := by
    have l1 : Tendsto (fun t : ℝ => b + t * r t) (𝓝[≠] (0 : ℝ)) (𝓝 (b + (0 : ℝ) * r 0)) :=
      ((continuousAt_const.add (hid.mul hr)).tendsto).mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun t : ℝ => b' + t * r' t) (𝓝[≠] (0 : ℝ)) (𝓝 (b' + (0 : ℝ) * r' 0)) :=
      ((continuousAt_const.add (hid.mul hr')).tendsto).mono_left nhdsWithin_le_nhds
    have e : (fun t : ℝ => b + t * r t) =ᶠ[𝓝[≠] (0 : ℝ)] fun t => b' + t * r' t :=
      eventually_nhdsWithin_of_forall fun t ht => h1 t ht
    simpa using tendsto_nhds_unique (l1.congr' e) l2
  subst hb
  have e : r =ᶠ[𝓝[≠] (0 : ℝ)] r' :=
    eventually_nhdsWithin_of_forall fun t ht => mul_left_cancel₀ (hne t ht) (by linear_combination h1 t ht)
  have l1 : Tendsto r (𝓝[≠] (0 : ℝ)) (𝓝 (r 0)) := hr.tendsto.mono_left nhdsWithin_le_nhds
  have l2 : Tendsto r' (𝓝[≠] (0 : ℝ)) (𝓝 (r' 0)) := hr'.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (l1.congr' e) l2

/-- The rotation field in the plane of `i`, `j` at `s`. -/
noncomputable def rot (i j : Fin (m + 2)) (z : Fin (m + 2) → ℂ) : Idx m → ℂ := emb (z i • Pi.single j 1 - z j • Pi.single i 1)

/-- The projection of `s` on the plane of `i`, `j`. -/
noncomputable def plane (i j : Fin (m + 2)) (z : Fin (m + 2) → ℂ) : Idx m → ℂ := emb (z i • Pi.single i 1 + z j • Pi.single j 1)

theorem continuous_rot (i j : Fin (m + 2)) : Continuous fun s : Rotor m => rot i j (spin s) := by
  have hspk : ∀ k, Continuous fun s : Rotor m => spin s k := fun k => (continuous_apply k).comp continuous_spin
  exact (LinearMap.continuous_of_finiteDimensional emb).comp (((hspk i).smul continuous_const).sub ((hspk j).smul continuous_const))

theorem continuous_plane (i j : Fin (m + 2)) : Continuous fun s : Rotor m => plane i j (spin s) := by
  have hspk : ∀ k, Continuous fun s : Rotor m => spin s k := fun k => (continuous_apply k).comp continuous_spin
  exact (LinearMap.continuous_of_finiteDimensional emb).comp (((hspk i).smul continuous_const).add ((hspk j).smul continuous_const))

theorem continuous_jet1 {X : Type*} [TopologicalSpace X] (F : MvPolynomial (Idx m) ℂ) {u v : X → Idx m → ℂ}
    (hu : Continuous u) (hv : Continuous v) : Continuous fun p => jet1 F (u p) (v p) := by
  simp only [jet1_apply]
  exact continuous_finset_sum _ fun k _ => ((continuous_apply k).comp hv).mul ((MvPolynomial.continuous_eval _).comp hu)

theorem continuous_jet2 {X : Type*} [TopologicalSpace X] (F : MvPolynomial (Idx m) ℂ) {u v w : X → Idx m → ℂ}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) : Continuous fun p => jet2 F (u p) (v p) (w p) := by
  simp only [jet2_eq_sum]
  exact continuous_finset_sum _ fun k _ => ((continuous_apply k).comp hv).mul (continuous_jet1 _ hu hw)

/-- Twice the rotation field at `s`. -/
noncomputable def rB (i j : Fin (m + 2)) (s : Rotor m) : Idx m → ℂ := (2 : ℂ) • rot i j (spin s)

/-- The second-order term of the rotation at `s`. -/
noncomputable def rD (i j : Fin (m + 2)) (s : Rotor m) : Idx m → ℂ := one1 s - (2 : ℂ) • plane i j (spin s)

theorem continuous_rB (i j : Fin (m + 2)) : Continuous fun s : Rotor m => rB i j s := by
  have h := continuous_rot (m := m) i j; unfold rB; fun_prop

theorem continuous_rD (i j : Fin (m + 2)) : Continuous fun s : Rotor m => rD i j s := by
  have h := continuous_plane (m := m) i j; have h' := continuous_one1 (m := m); unfold rD; fun_prop

/-- The rotation by the angle of half-tangent `t`, times `1 + t²`, is quadratic in `t`. -/
theorem rotation_quadratic {i j : Fin (m + 2)} (hij : i ≠ j) (t : ℝ) :
    ∃ U : EuclideanSpace ℝ (Fin (m + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 2)), ∀ s : Rotor m,
      one1 s + (t : ℂ) • (rB i j s + (t : ℂ) • rD i j s) = ((1 + t ^ 2 : ℝ) : ℂ) • one1 (sphereMap U s) := by
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  obtain ⟨U, hU⟩ := exists_rotation (m := m) hij (a := (1 - t ^ 2) / (1 + t ^ 2)) (b := 2 * t / (1 + t ^ 2)) (by field_simp; ring)
  refine ⟨U, fun s => ?_⟩
  have hc : (1 + (t : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos.ne'
  funext o
  rcases o with _ | k
  · simp [one1, rB, rD, rot, plane]; ring
  · have hs : spin (sphereMap U s) k = spin s k
        + (if k = i then (((1 - t ^ 2) / (1 + t ^ 2) - 1 : ℝ) : ℂ) * spin s i - ((2 * t / (1 + t ^ 2) : ℝ) : ℂ) * spin s j else 0)
        + (if k = j then ((2 * t / (1 + t ^ 2) : ℝ) : ℂ) * spin s i + (((1 - t ^ 2) / (1 + t ^ 2) - 1 : ℝ) : ℂ) * spin s j else 0) := by
      have := hU (s : EuclideanSpace ℝ (Fin (m + 2))) k
      simp only [spin, sphereMap, this]; split_ifs <;> push_cast <;> ring
    simp only [one1, rB, rD, rot, plane, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, t0_some, emb_some, smul_eq_mul, zero_add, hs,
      Pi.single_apply]
    by_cases hki : k = i
    · subst hki; simp only [if_true, if_neg hij]; push_cast; field_simp; ring
    · by_cases hkj : k = j
      · subst hkj; simp only [if_true, if_neg hki]; push_cast; field_simp; ring
      · simp only [if_neg hki, if_neg hkj]; push_cast; ring

theorem mean_quadratic {F : MvPolynomial (Idx m) ℂ} {N : ℕ} (hF : F.IsHomogeneous N) {i j : Fin (m + 2)} (hij : i ≠ j) (t : ℝ) :
    ∫ s, eval (one1 s + (t : ℂ) • (rB i j s + (t : ℂ) • rD i j s)) F ∂rotorMeasure m = ((1 + t ^ 2 : ℝ) : ℂ) ^ N * mean F := by
  obtain ⟨U, hU⟩ := rotation_quadratic (m := m) hij t
  simp only [hU, hom_eval_smul hF]
  rw [integral_const_mul, integral_isometry U (continuous_eval_one1 F)]; rfl

/-- An identity of means that is quadratic in `t`, compared at second order. -/
theorem second_order {f g : Rotor m → ℂ} {ψ : ℝ → Rotor m → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hψ : Continuous (Function.uncurry ψ)) {N : ℕ}
    (h : ∀ t : ℝ, ∫ s, (f s + t * g s + (t : ℂ) ^ 2 * ψ t s) ∂rotorMeasure m
      = ((1 + t ^ 2 : ℝ) : ℂ) ^ N * ∫ s, f s ∂rotorMeasure m) :
    ∫ s, ψ 0 s ∂rotorMeasure m = N * ∫ s, f s ∂rotorMeasure m := by
  have hψi : ∀ t, Integrable (ψ t) (rotorMeasure m) := fun t =>
    integrable_one1 (hψ.comp (continuous_const.prodMk continuous_id))
  have hΨ : Continuous fun t => ∫ s, ψ t s ∂rotorMeasure m := by
    have := continuous_parametric_integral_of_continuous (μ := rotorMeasure m) hψ isCompact_univ
    simpa using this
  set M := ∫ s, f s ∂rotorMeasure m with hM
  have hkey := jet_unique_real (a := M) (b := ∫ s, g s ∂rotorMeasure m) (r := fun t => ∫ s, ψ t s ∂rotorMeasure m)
    (a' := M) (b' := 0) (r' := fun t => (∑ k ∈ Finset.range N, ((1 + t ^ 2 : ℝ) : ℂ) ^ k) * M) hΨ.continuousAt
    (Continuous.continuousAt (by fun_prop)) (fun t => by
      have h3 := h t
      have i1 : Integrable (fun s => f s + t * g s) (rotorMeasure m) := integrable_one1 (hf.add (continuous_const.mul hg))
      rw [integral_add i1 ((hψi t).const_mul _),
        integral_add (integrable_one1 hf) ((integrable_one1 hg).const_mul _), integral_const_mul, integral_const_mul, ← hM] at h3
      have h4 := mul_geom_sum (((1 + t ^ 2 : ℝ) : ℂ)) N
      have h5 : (((1 + t ^ 2 : ℝ) : ℂ)) - 1 = (t : ℂ) ^ 2 := by push_cast; ring
      rw [h5] at h4
      rw [h3]; linear_combination -M * h4)
  simpa using hkey

/-- **The mean of a second derivative along rotations vanishes.** -/
theorem mean_rotation {F : MvPolynomial (Idx m) ℂ} {N : ℕ} (hF : F.IsHomogeneous N) {i j : Fin (m + 2)} (hij : i ≠ j) :
    ∫ s : Rotor m, (jet2 F (one1 s) (rot i j (spin s)) (rot i j (spin s)) - jet1 F (one1 s) (plane i j (spin s))) ∂rotorMeasure m = 0 := by
  obtain ⟨ρ, hρ, h1, h2⟩ := exists_jet F
  have hB := continuous_rB (m := m) i j
  have hD := continuous_rD (m := m) i j
  have h1c := continuous_one1 (m := m)
  have hψ : Continuous (Function.uncurry fun (t : ℝ) (s : Rotor m) =>
      jet1 F (one1 s) (rD i j s) + ρ (one1 s, rB i j s + (t : ℂ) • rD i j s, t)) := by
    refine ((continuous_jet1 F h1c hD).comp continuous_snd).add (hρ.comp ?_)
    have : Continuous fun p : ℝ × Rotor m => (p.1 : ℂ) := Complex.continuous_ofReal.comp continuous_fst
    exact (h1c.comp continuous_snd).prodMk (((hB.comp continuous_snd).add (this.smul (hD.comp continuous_snd))).prodMk this)
  have hkey := second_order (N := N) (continuous_eval_one1 F) (continuous_jet1 F h1c hB) hψ (fun t => by
    have h3 := mean_quadratic hF hij t
    rw [mean] at h3
    rw [← h3]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [h1, map_add, map_smul, smul_eq_mul]; ring)
  have hψ0 : ∀ s : Rotor m, jet1 F (one1 s) (rD i j s) + ρ (one1 s, rB i j s + ((0 : ℝ) : ℂ) • rD i j s, ((0 : ℝ) : ℂ))
      = N * eval (one1 s) F
        + 2 * (jet2 F (one1 s) (rot i j (spin s)) (rot i j (spin s)) - jet1 F (one1 s) (plane i j (spin s))) := by
    intro s
    simp only [rB, rD, Complex.ofReal_zero, zero_smul, add_zero, h2, map_sub, map_smul, hom_jet1_self hF, LinearMap.smul_apply,
      smul_eq_mul]; ring
  have hI : Continuous fun s : Rotor m => jet2 F (one1 s) (rot i j (spin s)) (rot i j (spin s)) - jet1 F (one1 s) (plane i j (spin s)) :=
    (continuous_jet2 F h1c (continuous_rot i j) (continuous_rot i j)).sub (continuous_jet1 F h1c (continuous_plane i j))
  simp only [hψ0] at hkey
  rw [integral_add ((integrable_one1 (continuous_eval_one1 F)).const_mul _) ((integrable_one1 hI).const_mul _), integral_const_mul,
    integral_const_mul, add_eq_left] at hkey
  exact (mul_eq_zero.1 hkey).resolve_left two_ne_zero

/-- On the sphere `lap F` is half the sum of the second derivatives along rotations. -/
theorem lap_eq_rotations (F : MvPolynomial (Idx m) ℂ) (s : Rotor m) :
    eval (one1 s) (lap F) = 1 / 2 * ∑ i, ∑ j, if i = j then 0 else
      (jet2 F (one1 s) (rot i j (spin s)) (rot i j (spin s)) - jet1 F (one1 s) (plane i j (spin s))) := by
  set Y : Idx m → ℂ := one1 s
  set z := spin s with hz
  have hsp : sp Y = z := by funext j; simp [sp, Y, one1, hz]
  have hY0 : Y none = 1 := by simp [Y, one1]
  let H : Fin (m + 2) → Fin (m + 2) → ℂ := fun i j => jet2 F Y (emb (Pi.single i 1)) (emb (Pi.single j 1))
  let G : Fin (m + 2) → ℂ := fun i => jet1 F Y (emb (Pi.single i 1))
  have hsymm : ∀ i j, H i j = H j i := fun i j => jet2_symm _ _ _ _
  have hzs : emb z = ∑ i, z i • (emb (Pi.single i 1 : Fin (m + 2) → ℂ) : Idx m → ℂ) := by
    simp only [← map_smul, ← map_sum]
    congr 1; funext k; simp [Finset.sum_apply, Pi.single_apply]
  have hterm : ∀ i j, (if i = j then 0 else (jet2 F Y (rot i j z) (rot i j z) - jet1 F Y (plane i j z)))
      = z i ^ 2 * H j j + z j ^ 2 * H i i - 2 * (z i * z j * H i j) - (z i * G i + z j * G j) + (if i = j then 2 * (z i * G i) else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [if_true]; ring
    · simp only [if_neg hij, rot, plane, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      change _ = _
      have := hsymm i j
      simp only [H, G] at this ⊢
      rw [← this]; ring
  have hz1 : ∑ i, z i ^ 2 = 1 := spin_sq s
  have hG : jet1 F Y (emb z) = ∑ i, z i * G i := by rw [hzs, map_sum]; simp only [map_smul, smul_eq_mul, G]
  have hH : jet2 F Y (emb z) (emb z) = ∑ i, ∑ j, z i * z j * H i j := by
    rw [hzs, map_sum (jet2 F Y), LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul (jet2 F Y), LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]; simp only [H]; ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have e1 : ∑ i, ∑ j, z i ^ 2 * H j j = ∑ j, H j j := by
    simp only [← Finset.mul_sum]; rw [← Finset.sum_mul, hz1, one_mul]
  have e2 : ∑ i, ∑ j, z j ^ 2 * H i i = ∑ j, H j j := by
    simp only [← Finset.sum_mul, hz1, one_mul]
  have e3 : ∑ i, ∑ j, 2 * (z i * z j * H i j) = 2 * jet2 F Y (emb z) (emb z) := by
    rw [hH]; simp only [Finset.mul_sum]
  have e4 : ∑ i : Fin (m + 2), ∑ _j : Fin (m + 2), z i * G i = (m + 2) * jet1 F Y (emb z) := by
    rw [hG, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp
  have e5 : ∑ _i : Fin (m + 2), ∑ j, z j * G j = (m + 2) * jet1 F Y (emb z) := by rw [hG]; simp
  have e6 : ∑ i, 2 * (z i * G i) = 2 * jet1 F Y (emb z) := by rw [hG, Finset.mul_sum]
  rw [e1, e2, e3, e4, e5, e6, eval_lap, hY0, hsp]
  change 1 ^ 2 * ∑ j, H j j - _ - _ = _
  ring

/-- **The mean of the Laplacian vanishes.** -/
theorem mean_lap {F : MvPolynomial (Idx m) ℂ} {N : ℕ} (hF : F.IsHomogeneous N) : mean (lap F) = 0 := by
  have hcont : ∀ i j, Continuous fun s : Rotor m =>
      (if i = j then 0 else (jet2 F (one1 s) (rot i j (spin s)) (rot i j (spin s)) - jet1 F (one1 s) (plane i j (spin s))) : ℂ) := by
    intro i j
    by_cases hij : i = j
    · simp only [if_pos hij]; exact continuous_const
    · simp only [if_neg hij]
      exact (continuous_jet2 F continuous_one1 (continuous_rot i j) (continuous_rot i j)).sub (continuous_jet1 F continuous_one1 (continuous_plane i j))
  unfold mean
  simp only [lap_eq_rotations]
  rw [integral_const_mul, integral_finset_sum _ fun i _ => integrable_one1 (continuous_finset_sum _ fun j _ => hcont i j)]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
  rw [integral_finset_sum _ fun j _ => integrable_one1 (hcont i j)]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : i = j
  · simp only [if_pos hij, integral_zero]
  · simp only [if_neg hij]; exact mean_rotation hF hij

/-! ## The spectral decomposition -/

theorem euler_mul_X0 (n : ℕ) (P : MvPolynomial (Idx m) ℂ) : euler (X none ^ n * P) = X none ^ n * euler P := by
  have h : ∀ j : Fin (m + 2), pderiv (some j) (X none ^ n * P) = X none ^ n * pderiv (some j) P := fun j => by
    rw [pderiv_mul, pderiv_pow, pderiv_X_of_ne (by simp)]; ring
  simp only [euler, h, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

theorem lap_mul_X0 (n : ℕ) (P : MvPolynomial (Idx m) ℂ) : lap (X none ^ n * P) = X none ^ n * lap P := by
  have h : ∀ (Q : MvPolynomial (Idx m) ℂ) (j : Fin (m + 2)), pderiv (some j) (X none ^ n * Q) = X none ^ n * pderiv (some j) Q := fun Q j => by
    rw [pderiv_mul, pderiv_pow, pderiv_X_of_ne (by simp)]; ring
  simp only [lap, h, euler_mul_X0, ← Finset.mul_sum, smul_eq_C_mul]; ring

theorem euler_add (P Q : MvPolynomial (Idx m) ℂ) : euler (P + Q) = euler P + euler Q := by
  simp [euler, mul_add, Finset.sum_add_distrib]
theorem euler_smul (a : ℂ) (P : MvPolynomial (Idx m) ℂ) : euler (a • P) = a • euler P := by
  simp [euler, Finset.smul_sum, (pderiv _).map_smul]
theorem lap_add (P Q : MvPolynomial (Idx m) ℂ) : lap (P + Q) = lap P + lap Q := by
  simp only [lap, euler_add, map_add, Finset.sum_add_distrib, mul_add, smul_add]; ring
theorem lap_smul (a : ℂ) (P : MvPolynomial (Idx m) ℂ) : lap (a • P) = a • lap P := by
  simp only [lap, euler_smul, (pderiv _).map_smul, ← Finset.smul_sum]
  simp only [smul_eq_C_mul]; ring
theorem lap_sum {ι : Type*} (S : Finset ι) (P : ι → MvPolynomial (Idx m) ℂ) : lap (∑ i ∈ S, P i) = ∑ i ∈ S, lap (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [lap, euler]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lap_add, ih]

theorem euler_eq {G : MvPolynomial (Idx m) ℂ} {k : ℕ} (hG : G.IsHomogeneous k) :
    euler G = (k : ℂ) • G - X none * pderiv none G := by
  have := hG.sum_X_mul_pderiv
  rw [Fintype.sum_option] at this
  rw [euler, eq_sub_iff_add_eq, add_comm, this, Nat.cast_smul_eq_nsmul]

/-- For `G` homogeneous of degree `k + 1`, `lap G + (k + 1)(k + 1 + m) G` is divisible by `X₀`. -/
theorem lap_eq {G : MvPolynomial (Idx m) ℂ} {k : ℕ} (hG : G.IsHomogeneous (k + 1)) :
    lap G = -(((k + 1) * (k + 1 + m) : ℂ) • G) + X none * (X none * ∑ j, pderiv (some j) (pderiv (some j) G)
      + euler (pderiv none G) + ((k + 1 + m : ℂ)) • pderiv none G) := by
  have h1 := euler_eq hG
  have h2 : euler (euler G) = ((k + 1 : ℕ) : ℂ) • euler G - X none * euler (pderiv none G) := by
    conv_lhs => rw [h1]
    have := euler_mul_X0 1 (pderiv none G)
    rw [pow_one] at this
    rw [sub_eq_add_neg, euler_add, euler_smul, ← neg_one_smul ℂ, euler_smul, this, neg_one_smul, ← sub_eq_add_neg]
  rw [lap, h2, h1]
  simp only [smul_eq_C_mul, map_mul, map_add, map_one, Nat.cast_add, Nat.cast_one]
  ring

/-- **The spectral decomposition of the Laplacian.** -/
theorem spectral : ∀ (k : ℕ) (G : MvPolynomial (Idx m) ℂ), G.IsHomogeneous k → ∃ c : ℕ → MvPolynomial (Idx m) ℂ,
    (∀ j, (c j).IsHomogeneous j) ∧ (∀ j, lap (c j) = -((j * (j + m) : ℂ) • c j)) ∧
      G = ∑ j ∈ Finset.range (k + 1), X none ^ (k - j) * c j := by
  intro k
  induction k with
  | zero =>
    intro G hG
    refine ⟨fun j => if j = 0 then G else 0, fun j => ?_, fun j => ?_, by simp⟩
    · by_cases hj : j = 0
      · subst hj; simpa using hG
      · simp only [if_neg hj]; exact isHomogeneous_zero _ _ _
    · by_cases hj : j = 0
      · subst hj
        rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hG
        simp only [if_true, Nat.cast_zero, zero_mul, zero_smul, neg_zero]
        rw [hG]; simp [lap, euler]
      · simp [hj, lap, euler]
  | succ k ih =>
    intro G hG
    set G' := X none * ∑ j, pderiv (some j) (pderiv (some j) G) + euler (pderiv none G) + ((k + 1 + m : ℂ)) • pderiv none G with hG'
    have hp : (pderiv none G).IsHomogeneous k := by simpa using hG.pderiv (i := none)
    have hG'h : G'.IsHomogeneous k := by
      refine (IsHomogeneous.add ?_ (euler_hom hp)).add ?_
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · have : ∀ j : Fin (m + 2), pderiv (some j) (pderiv (some j) G) = 0 := fun j => by
            have h : (pderiv (some j) G).IsHomogeneous 0 := by simpa using hG.pderiv (i := some j)
            rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
            rw [h, pderiv_C]
          simp only [this, Finset.sum_const_zero, mul_zero]; exact isHomogeneous_zero _ _ _
        · have := (isHomogeneous_X ℂ (none : Idx m)).mul
            (IsHomogeneous.sum Finset.univ _ _ fun j _ => (hG.pderiv (i := some j)).pderiv (i := some j))
          rwa [show 1 + (k + 1 - 1 - 1) = k by omega] at this
      · have := (isHomogeneous_C (Idx m) (k + 1 + m : ℂ)).mul hp
        rwa [zero_add, ← smul_eq_C_mul] at this
    obtain ⟨c, hc1, hc2, hc3⟩ := ih G' hG'h
    let μ : ℕ → ℂ := fun j => (k + 1) * (k + 1 + m) - j * (j + m)
    have hμ : ∀ j ∈ Finset.range (k + 1), μ j ≠ 0 := by
      intro j hj
      have hj' : j < k + 1 := Finset.mem_range.1 hj
      have h1 : j * (j + m) < (k + 1) * (k + 1 + m) := by nlinarith
      have h2 : ((j * (j + m) : ℕ) : ℂ) ≠ (((k + 1) * (k + 1 + m) : ℕ) : ℂ) := by exact_mod_cast h1.ne
      simp only [μ]; intro h; apply h2; push_cast; linear_combination -h
    let e := G - ∑ j ∈ Finset.range (k + 1), (μ j)⁻¹ • (X none ^ (k + 1 - j) * c j)
    have hhom : ∀ j ∈ Finset.range (k + 1), (X none ^ (k + 1 - j) * c j).IsHomogeneous (k + 1) := by
      intro j hj
      have := ((isHomogeneous_X ℂ (none : Idx m)).pow (k + 1 - j)).mul (hc1 j)
      rwa [show 1 * (k + 1 - j) + j = k + 1 by have := Finset.mem_range.1 hj; omega] at this
    have he : e.IsHomogeneous (k + 1) := by
      refine hG.sub (IsHomogeneous.sum _ _ _ fun j hj => ?_)
      have := (isHomogeneous_C (Idx m) (μ j)⁻¹).mul (hhom j hj)
      rwa [zero_add, ← smul_eq_C_mul] at this
    have hel : lap e = -(((k + 1 : ℕ) * ((k + 1 : ℕ) + m) : ℂ) • e) := by
      have h1 : lap e = lap G - ∑ j ∈ Finset.range (k + 1), (μ j)⁻¹ • (X none ^ (k + 1 - j) * lap (c j)) := by
        simp only [e]
        rw [sub_eq_add_neg, lap_add, ← neg_one_smul ℂ, lap_smul, lap_sum, neg_one_smul, ← sub_eq_add_neg]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [lap_smul, lap_mul_X0]
      have h2 : X none * G' = ∑ j ∈ Finset.range (k + 1), X none ^ (k + 1 - j) * c j := by
        rw [hc3, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← mul_assoc, ← pow_succ', show k - j + 1 = k + 1 - j by have := Finset.mem_range.1 hj; omega]
      rw [h1, lap_eq hG, ← hG', h2]
      simp only [e, smul_sub, neg_sub, Finset.smul_sum]
      have h3 : ∀ j ∈ Finset.range (k + 1), X none ^ (k + 1 - j) * c j - (μ j)⁻¹ • (X none ^ (k + 1 - j) * lap (c j))
          = (((k + 1 : ℕ) * ((k + 1 : ℕ) + m) : ℂ)) • ((μ j)⁻¹ • (X none ^ (k + 1 - j) * c j)) := by
        intro j hj
        have h4 : (1 : ℂ) + (μ j)⁻¹ * (j * (j + m)) = ((k + 1) * (k + 1 + m)) * (μ j)⁻¹ := by
          have := hμ j hj
          field_simp; simp only [μ]; ring
        have h5 := congrArg (C : ℂ → MvPolynomial (Idx m) ℂ) h4
        rw [hc2 j]
        simp only [smul_eq_C_mul, map_mul, map_add, map_one, Nat.cast_add, Nat.cast_one] at h5 ⊢
        linear_combination (X none ^ (k + 1 - j) * c j) * h5
      rw [← Finset.sum_congr rfl h3, Finset.sum_sub_distrib]
      push_cast; abel
    refine ⟨fun j => if j = k + 1 then e else (μ j)⁻¹ • c j, fun j => ?_, fun j => ?_, ?_⟩
    · by_cases hj : j = k + 1
      · subst hj; simpa using he
      · simp only [if_neg hj]
        have := (isHomogeneous_C (Idx m) (μ j)⁻¹).mul (hc1 j)
        rwa [zero_add, ← smul_eq_C_mul] at this
    · by_cases hj : j = k + 1
      · subst hj; simpa using hel
      · simp only [if_neg hj]; rw [lap_smul, hc2 j, smul_neg, smul_comm]
    · rw [Finset.sum_range_succ]
      have h1 : ∑ j ∈ Finset.range (k + 1), X none ^ (k + 1 - j) * (if j = k + 1 then e else (μ j)⁻¹ • c j)
          = ∑ j ∈ Finset.range (k + 1), (μ j)⁻¹ • (X none ^ (k + 1 - j) * c j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [if_neg (Finset.mem_range.1 hj).ne, mul_smul_comm]
      rw [h1]; simp [e]

end RH.RotorLeeYang
