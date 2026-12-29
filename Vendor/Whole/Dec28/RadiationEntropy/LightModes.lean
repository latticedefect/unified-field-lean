import Vendor.Whole.Dec28.RadiationEntropy.SolidHarmonics

/-!
# Light on the three-sphere has `2(n² − 1)` modes at the frequency `n`

Tom, 2026-12-28: "Prove the mode counts for light and fermions".

In four dimensions Maxwell's equations do not feel a change of scale (`conformal_four`: the factors of `√det g · g^{ii} · g^{jj}` cancel). A closed universe times time is flat four-space without its centre, with
the distance divided out (`cylinder_metric`), and the logarithm of the distance is the time, imaginary. So a vibration of light on the sphere is a solution of Maxwell's equations in flat four-space that only
stretches when the distance grows: a vector potential `V` of homogeneous polynomials, with no component along the time, `x · V = 0`.

* `lightModes l`: homogeneous of degree `l`, `x · V = 0`, `∑ ∂ᵢ Fᵢⱼ = 0`. `light_scaling`: going out by the factor `e^τ` multiplies the potential by `e^{(l + 1)τ}`: the frequency is `n = l + 1`.
* `mem_lightModes_iff`: they are the harmonic, divergence-free fields tangent to the spheres.
* **`light_count`**: there are `2(n² − 1)` of them.
* `curl`, the rotation on the sphere, `(curl V)ᵢ = ∑ ε_{ijkm} xⱼ ∂ₖ V_m`: **`curl_curl`** `= n²`, so `cos(ωη) V` solves the wave equation of light exactly for `ω² = n²` (`light_wave_iff`).
  **`light_count_hand`**: `n² − 1` of them turn to the left, `curl V = n V`, and `n² − 1` to the right.
* **`light_complete`**: every polynomial vector field on the sphere is a sum of these modes, of a gradient, which is no light at all but a change of gauge, and of a field along the time. So there are no others.
* `hopf_light`: the lowest notes, `n = 2`, are the fields `x ↦ M x` with `M` antisymmetric; `hopf_circle`: for `M² = −1` the lines of the field are circles, the fibres of Hopf's fibration.

**Triviality.** `lightModes` is defined by Maxwell's equations and the count is a theorem about ranks. That smooth modes are polynomials is not needed for the gas and is not said; `light_complete` is about
polynomials.

Used by name: `modes_count`; the tree's `harmonicHomogeneousSubmodule` and what is proved of it (`Vendor/Whole/Dec24/MetricCodes/Part04.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.RadiationEntropy

open MvPolynomial SpherePacking

/-! ## 1. Why flat space -/

/-- **In four dimensions the scale of space drops out of Maxwell's equations**: for the metric `φ² δ` the weight `√det g · g^{ii} · g^{jj}` of `F_{ij}` is one. -/
theorem conformal_four {φ : ℝ} (h : φ ≠ 0) : √((φ ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det) * (φ ^ 2)⁻¹ * (φ ^ 2)⁻¹ = 1 := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, show (φ ^ 2) ^ 4 = (φ ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  field_simp

/-- **Flat four-space over the square of the distance is time and a sphere**: along `x = e^τ θ` with `|θ| = 1`, `|x'|²/|x|² = τ'² + |θ'|²`. -/
theorem cylinder_metric {τ : ℝ → ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin 4)} {s τ' : ℝ} {θ' : EuclideanSpace ℝ (Fin 4)} (hτ : HasDerivAt τ τ' s) (hθ : HasDerivAt θ θ' s) (h1 : ∀ s, ‖θ s‖ = 1) :
    ‖deriv (fun s => Real.exp (τ s) • θ s) s‖ ^ 2 / ‖Real.exp (τ s) • θ s‖ ^ 2 = τ' ^ 2 + ‖θ'‖ ^ 2 := by
  have h2 : inner ℝ (θ s) θ' = 0 := by
    have e : HasDerivAt (fun s => ‖θ s‖ ^ 2) (2 * inner ℝ (θ s) θ') s := hθ.norm_sq
    have c : (fun s => ‖θ s‖ ^ 2) = fun _ => (1 : ℝ) := funext fun s => by rw [h1 s, one_pow]
    rw [c] at e
    linarith [e.unique (hasDerivAt_const s (1 : ℝ))]
  have d : HasDerivAt (fun s => Real.exp (τ s) • θ s) _ s := hτ.exp.smul hθ
  rw [show deriv (fun s => Real.exp (τ s) • θ s) s = Real.exp (τ s) • (θ' + τ' • θ s) by rw [d.deriv, smul_add, smul_smul]]
  have h3 : ‖θ' + τ' • θ s‖ ^ 2 = τ' ^ 2 + ‖θ'‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, real_inner_comm, h2, norm_smul, h1 s, Real.norm_eq_abs, mul_one, sq_abs]; ring
  rw [norm_smul, norm_smul, mul_pow, mul_pow, h3, h1 s, one_pow, mul_one]
  have := Real.exp_pos (τ s)
  rw [Real.norm_of_nonneg this.le]; field_simp

/-! ## 2. Maxwell's equations -/

/-- The field of a potential, `Fᵢⱼ = ∂ᵢ Vⱼ − ∂ⱼ Vᵢ`. -/
def field (V : Fin 4 → Poly) (i j : Fin 4) : Poly := pderiv i (V j) - pderiv j (V i)

/-- The divergence, as a linear map. -/
def divg : (Fin 4 → Poly) →ₗ[ℝ] Poly := ∑ i, (pderiv i).toLinearMap ∘ₗ LinearMap.proj i

/-- The component along the time, `x · V`. -/
def radial : (Fin 4 → Poly) →ₗ[ℝ] Poly := ∑ i, LinearMap.mulLeft ℝ (X i) ∘ₗ LinearMap.proj i

theorem divg_apply (V : Fin 4 → Poly) : divg V = ∑ i, pderiv i (V i) := by simp [divg]
theorem radial_apply (V : Fin 4 → Poly) : radial V = ∑ i, X i * V i := by simp [radial]

/-- `∑ᵢ ∂ᵢ Fᵢⱼ = ΔVⱼ − ∂ⱼ div V`. -/
theorem maxwell_eq (V : Fin 4 → Poly) (j : Fin 4) : ∑ i, pderiv i (field V i j) = polynomialLaplacian 4 (V j) - pderiv j (divg V) := by
  have a : ∑ i, pderiv i (field V i j) = ∑ i, (pderiv i (pderiv i (V j)) - pderiv j (pderiv i (V i))) :=
    Finset.sum_congr rfl fun i _ => by rw [field, map_sub, mvPolynomial_pderiv_commute i j (V i)]
  rw [a, Finset.sum_sub_distrib, polynomialLaplacian_apply, divg_apply, map_sum]

/-- **The vibrations of light on the sphere of degree `l`**: homogeneous solutions of Maxwell's equations with no component along the time. -/
def lightModes (l : ℕ) : Submodule ℝ (Fin 4 → Poly) where
  carrier := {V | (∀ i, (V i).IsHomogeneous l) ∧ radial V = 0 ∧ ∀ j, ∑ i, pderiv i (field V i j) = 0}
  zero_mem' := ⟨fun _ => isHomogeneous_zero _ _ _, map_zero _, fun j => by simp [field]⟩
  add_mem' := fun {V W} h k => ⟨fun i => (h.1 i).add (k.1 i), by rw [map_add, h.2.1, k.2.1, add_zero], fun j => by
    have := congrArg₂ (· + ·) (h.2.2 j) (k.2.2 j)
    simp only [maxwell_eq, add_zero] at this ⊢
    rw [Pi.add_apply, map_add, map_add, map_add, ← this]; ring⟩
  smul_mem' := fun c V h => ⟨fun i => by
    rw [Pi.smul_apply, smul_eq_C_mul]; simpa using (isHomogeneous_C (Fin 4) c).mul (h.1 i), by rw [map_smul, h.2.1, smul_zero], fun j => by
    have := congrArg (c • ·) (h.2.2 j)
    simp only [maxwell_eq, smul_zero] at this ⊢
    rw [Pi.smul_apply, map_smul (polynomialLaplacian 4), map_smul divg, (pderiv j).map_smul, ← smul_sub, this]⟩

theorem radial_lap (V : Fin 4 → Poly) : polynomialLaplacian 4 (radial V) = 2 * divg V + ∑ j, X j * polynomialLaplacian 4 (V j) := by
  rw [radial_apply, map_sum, divg_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => lap_X_mul _ _

theorem divg_hom {l : ℕ} {V : Fin 4 → Poly} (h : ∀ i, (V i).IsHomogeneous (l + 1)) : (divg V).IsHomogeneous l := by
  rw [divg_apply]
  exact IsHomogeneous.sum _ _ _ fun i _ => by simpa using (h i).pderiv (i := i)

theorem divg_zero {V : Fin 4 → Poly} (h : ∀ i, (V i).IsHomogeneous 0) : divg V = 0 := by
  rw [divg_apply]; exact Finset.sum_eq_zero fun i _ => pd_const (h i) i

/-- **They are the harmonic, divergence-free fields tangent to the spheres.** -/
theorem mem_lightModes_iff {l : ℕ} {V : Fin 4 → Poly} : V ∈ lightModes l ↔ (∀ i, V i ∈ Har l) ∧ radial V = 0 ∧ divg V = 0 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hd : divg V = 0 := by
      cases l with
      | zero => exact divg_zero h1
      | succ l =>
        have e := euler4 (divg_hom h1)
        have k : ∑ j, X j * (polynomialLaplacian 4 (V j) - pderiv j (divg V)) = 0 := Finset.sum_eq_zero fun j _ => by rw [← maxwell_eq, h3 j, mul_zero]
        have r := radial_lap V
        rw [h2, map_zero] at r
        simp only [mul_sub, Finset.sum_sub_distrib, e] at k
        have c : (C ((l : ℝ) + 2) : Poly) * divg V = 0 := by
          rw [map_add, map_ofNat]; linear_combination -k - r
        rcases mul_eq_zero.1 c with h | h
        · rw [C_eq_zero] at h; have : (0 : ℝ) ≤ l := l.cast_nonneg; linarith
        · exact h
    exact ⟨fun i => mem_har.2 ⟨h1 i, by have := h3 i; rwa [maxwell_eq, hd, map_zero, sub_zero] at this⟩, h2, hd⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun i => (mem_har.1 (h1 i)).1, h2, fun j => by rw [maxwell_eq, h3, map_zero, sub_zero, (mem_har.1 (h1 j)).2]⟩

/-- **The frequency is `l + 1`**: along `x = e^τ θ` the part of the potential along the sphere, `e^τ V(x)`, is `e^{(l + 1)τ} V(θ)`. -/
theorem light_scaling {l : ℕ} {V : Fin 4 → Poly} (hV : V ∈ lightModes l) (τ : ℝ) (θ : Fin 4 → ℝ) (i : Fin 4) :
    Real.exp τ * eval (fun j => Real.exp τ * θ j) (V i) = Real.exp ((l + 1 : ℕ) * τ) * eval θ (V i) := by
  have h : eval (fun j => Real.exp τ * θ j) (V i) = Real.exp τ ^ l * eval θ (V i) := by
    rw [eval_eq', eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hw : ∑ j, d j = l := by
      have := (hV.1 i) (mem_support_iff.1 hd)
      rwa [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_congr rfl fun j _ => by rw [Pi.one_apply, smul_eq_mul, mul_one]] at this
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]; ring
  rw [h, Real.exp_nat_mul]; ring

/-! ## 3. The count -/

/-- The potential `xᵢ p − |x|² ∂ᵢp/(2(m + 1))`: harmonic, with a multiple of `p` as its divergence. -/
def lift (m : ℕ) (p : Poly) (i : Fin 4) : Poly := X i * p - C (1 / (2 * ((m : ℝ) + 1))) * (rsq * pderiv i p)

theorem lift_mem {m : ℕ} {p : Poly} (hp : p ∈ Har m) (i : Fin 4) : lift m p i ∈ Har (m + 1) := by
  obtain ⟨h1, h2⟩ := mem_har.1 hp
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have a : (rsq * pderiv i p).IsHomogeneous (m + 1) ∧ polynomialLaplacian 4 (rsq * pderiv i p) = C (4 * ((m : ℝ) + 1)) * pderiv i p := by
    cases m with
    | zero => rw [pd_const h1 i, mul_zero, mul_zero, map_zero]; exact ⟨isHomogeneous_zero _ _ _, rfl⟩
    | succ m =>
      have hd : (pderiv i p).IsHomogeneous m := by simpa using h1.pderiv (i := i)
      refine ⟨by simpa [Nat.add_comm, Nat.add_left_comm] using (radialPolynomial_isHomogeneous 4).mul hd, ?_⟩
      rw [polynomialLaplacian_radial_mul _ hd, lap_pderiv, h2, map_zero, mul_zero, add_zero]
      congr 2; push_cast; ring
  refine mem_har.2 ⟨?_, ?_⟩
  · refine IsHomogeneous.sub ?_ ?_
    · simpa [Nat.add_comm] using (isHomogeneous_X ℝ i).mul h1
    · simpa using (isHomogeneous_C (Fin 4) (1 / (2 * ((m : ℝ) + 1)))).mul a.1
  · rw [lift, map_sub, lap_X_mul, h2, mul_zero, add_zero, ← smul_eq_C_mul, map_smul, a.2, smul_eq_C_mul, ← mul_assoc, ← map_mul,
      show 1 / (2 * ((m : ℝ) + 1)) * (4 * ((m : ℝ) + 1)) = 2 by field_simp; norm_num, map_ofNat, sub_self]

theorem divg_lift {m : ℕ} {p : Poly} (hp : p ∈ Har m) : divg (lift m p) = C (((m : ℝ) + 2) ^ 2 / ((m : ℝ) + 1)) * p := by
  obtain ⟨h1, h2⟩ := mem_har.1 hp
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have e := euler4 h1
  rw [polynomialLaplacian_apply] at h2
  have s : divg (lift m p) = 4 * p + ∑ i, X i * pderiv i p - C (1 / (2 * ((m : ℝ) + 1))) * (2 * ∑ i, X i * pderiv i p + rsq * ∑ i, pderiv i (pderiv i p)) := by
    rw [divg_apply]
    simp only [lift, map_sub, pderiv_mul, pderiv_C, pderiv_radialPolynomial, pd_X, if_true, zero_mul, zero_add, one_mul, Fin.sum_univ_four]
    ring
  rw [s, h2, e, mul_zero, add_zero]
  have k : (C (((m : ℝ) + 2) ^ 2 / ((m : ℝ) + 1)) : Poly) = 4 + C (m : ℝ) - C (1 / (2 * ((m : ℝ) + 1))) * (2 * C (m : ℝ)) := by
    rw [← map_ofNat (C : ℝ →+* Poly) 4, ← map_ofNat (C : ℝ →+* Poly) 2, ← map_mul, ← map_mul, ← map_add, ← map_sub]
    congr 1; field_simp; ring
  rw [k]; ring

theorem grad_facts {l : ℕ} {q : Poly} (hq : q ∈ Har (l + 1)) : (∀ i, pderiv i q ∈ Har l) ∧ divg (fun i => pderiv i q) = 0 ∧ radial (fun i => pderiv i q) = C ((l : ℝ) + 1) * q := by
  obtain ⟨h1, h2⟩ := mem_har.1 hq
  refine ⟨har_pderiv hq, ?_, ?_⟩
  · rw [divg_apply, ← polynomialLaplacian_apply, h2]
  · rw [radial_apply, euler4 h1]; push_cast; rfl

theorem radial_mem {l : ℕ} {V : Fin 4 → Poly} (h : ∀ i, V i ∈ Har l) (hd : divg V = 0) : radial V ∈ Har (l + 1) := by
  refine mem_har.2 ⟨?_, ?_⟩
  · rw [radial_apply]
    exact IsHomogeneous.sum _ _ _ fun i _ => by simpa [Nat.add_comm] using (isHomogeneous_X ℝ i).mul (mem_har.1 (h i)).1
  · rw [radial_lap, hd, mul_zero, zero_add]
    exact Finset.sum_eq_zero fun j _ => by rw [(mem_har.1 (h j)).2, mul_zero]

/-- Fields of harmonics of degree `l`. -/
abbrev HarField (l : ℕ) := Fin 4 → Har l

/-- A field of harmonics as a field of polynomials. -/
def coeField (l : ℕ) : HarField l →ₗ[ℝ] (Fin 4 → Poly) := LinearMap.pi fun i => (Har l).subtype ∘ₗ LinearMap.proj i

@[simp] theorem coeField_apply {l : ℕ} (V : HarField l) (i : Fin 4) : coeField l V i = V i := rfl

theorem coeField_inj (l : ℕ) : Function.Injective (coeField l) := fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

theorem finrank_harField (l : ℕ) : Module.finrank ℝ (HarField l) = 4 * (l + 1) ^ 2 := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, modes_count, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The divergence from degree `m + 1` to degree `m`. -/
def divH (m : ℕ) : HarField (m + 1) →ₗ[ℝ] Har m := LinearMap.codRestrict _ (divg ∘ₗ coeField (m + 1)) fun V => by
  rw [LinearMap.comp_apply, divg_apply]
  exact Submodule.sum_mem _ fun i _ => har_pderiv (V i).2 i

theorem divH_surj (m : ℕ) : Function.Surjective (divH m) := fun p => by
  have hc : ((m : ℝ) + 2) ^ 2 / ((m : ℝ) + 1) ≠ 0 := by positivity
  refine ⟨(((m : ℝ) + 2) ^ 2 / ((m : ℝ) + 1))⁻¹ • fun i => ⟨lift m p i, lift_mem p.2 i⟩, ?_⟩
  rw [map_smul]
  refine Subtype.ext ?_
  have h : ((divH m fun i => ⟨lift m p i, lift_mem p.2 i⟩ : Har m) : Poly) = divg (lift m p) := rfl
  rw [Submodule.coe_smul, h, divg_lift p.2, smul_eq_C_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]

/-- The part along the time of a divergence-free field. -/
def radH (m : ℕ) : LinearMap.ker (divH m) →ₗ[ℝ] Har (m + 2) := LinearMap.codRestrict _ ((radial ∘ₗ coeField (m + 1)) ∘ₗ (LinearMap.ker (divH m)).subtype) fun V =>
  radial_mem (fun i => (V.1 i).2) (congrArg Subtype.val (LinearMap.mem_ker.1 V.2))

theorem radH_surj (m : ℕ) : Function.Surjective (radH m) := fun q => by
  obtain ⟨g1, g2, g3⟩ := grad_facts q.2
  have hc : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  let G : LinearMap.ker (divH m) := ⟨fun i => ⟨pderiv i q, g1 i⟩, LinearMap.mem_ker.2 (Subtype.ext g2)⟩
  refine ⟨(((m + 1 : ℕ) : ℝ) + 1)⁻¹ • G, ?_⟩
  rw [map_smul]
  refine Subtype.ext ?_
  have h : ((radH m G : Har (m + 2)) : Poly) = radial (fun i => pderiv i (q : Poly)) := rfl
  rw [Submodule.coe_smul, h, g3, smul_eq_C_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]

/-- What is left are the modes of light. -/
def lightEquiv (m : ℕ) : LinearMap.ker (radH m) ≃ₗ[ℝ] lightModes (m + 1) := by
  refine LinearEquiv.ofBijective (LinearMap.codRestrict _ (coeField (m + 1) ∘ₗ (LinearMap.ker (divH m)).subtype ∘ₗ (LinearMap.ker (radH m)).subtype) fun V => ?_) ⟨fun _ _ h => ?_, fun V => ?_⟩
  · exact mem_lightModes_iff.2 ⟨fun i => (V.1.1 i).2, congrArg Subtype.val (LinearMap.mem_ker.1 V.2), congrArg Subtype.val (LinearMap.mem_ker.1 V.1.2)⟩
  · exact Subtype.ext (Subtype.ext (coeField_inj _ (congrArg Subtype.val h)))
  · obtain ⟨h1, h2, h3⟩ := mem_lightModes_iff.1 V.2
    exact ⟨⟨⟨fun i => ⟨V.1 i, h1 i⟩, LinearMap.mem_ker.2 (Subtype.ext h3)⟩, LinearMap.mem_ker.2 (Subtype.ext h2)⟩, rfl⟩

theorem lightModes_zero : lightModes 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun V hV => funext fun j => ?_
  have h := congrArg (pderiv j) hV.2.1
  rw [radial_apply, map_sum, map_zero] at h
  show V j = 0
  simpa only [pderiv_mul, pd_X, pd_const (hV.1 _), ite_mul, one_mul, zero_mul, mul_zero, add_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] using h

/-- **Light has `2(n² − 1)` modes at the frequency `n = l + 1`.** -/
theorem light_count (l : ℕ) : Module.finrank ℝ (lightModes l) = 2 * ((l + 1) ^ 2 - 1) := by
  cases l with
  | zero => rw [lightModes_zero, finrank_bot]; norm_num
  | succ m =>
    have h1 := (divH m).finrank_range_add_finrank_ker
    have h2 := (radH m).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (divH_surj m), finrank_top, modes_count, finrank_harField] at h1
    rw [LinearMap.range_eq_top.2 (radH_surj m), finrank_top, modes_count, (lightEquiv m).finrank_eq] at h2
    have e1 : (m + 1 + 1) ^ 2 = m ^ 2 + 4 * m + 4 := by ring
    have e2 : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
    have e3 : (m + 2 + 1) ^ 2 = m ^ 2 + 6 * m + 9 := by ring
    rw [e1, e2] at h1; rw [e3] at h2; rw [e1]
    omega

end RH.RadiationEntropy
