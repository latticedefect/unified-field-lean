import Vendor.Whole.Dec28.RadiationEntropy.WeylModes

/-!
# A Weyl fermion on the three-sphere has `2(ν² − ¼)` modes at the frequency `ν`

Tom, 2026-12-28: "Prove the mode counts for light and fermions".

As for light (`LightModes.lean`), a massless spinor does not feel the scale of space, and its vibrations on the sphere are the homogeneous solutions of Weyl's equation in flat four-space.

* `diracS`: the Dirac operator of the sphere. It is an operator on the sphere, since it passes `|x|²` (`dirac_rsq`), and **`weyl_iff_dirac`**: Weyl's equation in flat space says that `E + 3/2` is `diracS`, where `E`
  counts the degree. So a solution of degree `l` has the frequency `ν = l + 3/2`.
* `weylPos l`: the solutions of degree `l`, `diracS = l + 3/2` (`dirac_pos`): the particles. `weylNeg l`: `diracS = −(l + 3/2)` (`dirac_neg`): the antiparticles. **`weyl_wave_iff`**.
* **`weyl_count`**: `(l + 1)(l + 2) = ν² − ¼` of each. **`fermion_count`**: `2(ν² − ¼)` together.
* **`weyl_complete`**: on the sphere every polynomial spinor is a sum of these modes. So there are no others, and none at `ν = ½`.

The count: Weyl's operator takes the spinors of degree `l + 1` onto those of degree `l`, because the Laplacian is onto (`homogeneousLaplacian_surjective`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.RadiationEntropy

open MvPolynomial SpherePacking

/-! ## 1. The Dirac operator of the sphere -/

/-- The degree, as an operator on spinors. -/
def eulS : Spin →ₗ[ℂ] Spin := LinearMap.pi fun a => ∑ i, LinearMap.mulLeft ℂ (X i) ∘ₗ (pderiv i).toLinearMap ∘ₗ LinearMap.proj a

theorem eulS_apply (ψ : Spin) (a : Fin 2) : eulS ψ a = eul (ψ a) := by simp [eulS, eul]

theorem eulS_hom {l : ℕ} {ψ : Spin} (h : ∀ a, (ψ a).IsHomogeneous l) : eulS ψ = (l : ℂ) • ψ := funext fun a => by
  rw [eulS_apply, eul_hom (h a), Pi.smul_apply, smul_eq_C_mul]

/-- **The Dirac operator of the three-sphere**, `3/2 + E − ∑ q_μ* x_μ ∑ q_ν ∂_ν`. -/
def diracS : Spin →ₗ[ℂ] Spin := (3 / 2 : ℂ) • LinearMap.id + eulS - slashBar ∘ₗ weylOp

theorem diracS_apply (ψ : Spin) : diracS ψ = (3 / 2 : ℂ) • ψ + eulS ψ - slashBar (weylOp ψ) := rfl

theorem pd_rsqC (i : Fin 4) : pderiv i rsqC = 2 * X i := by
  classical
  simp [rsqC, Pi.single_apply]

/-- **It is an operator on the sphere**: it passes `|x|²`. -/
theorem dirac_rsq (ψ : Spin) : diracS (fun a => rsqC * ψ a) = fun a => rsqC * diracS ψ a := by
  have e : ∀ a, eul (rsqC * ψ a) = rsqC * eul (ψ a) + 2 * rsqC * ψ a := fun a => by
    simp only [eul, pderiv_mul, pd_rsqC]
    rw [Finset.mul_sum]
    have : 2 * rsqC * ψ a = ∑ i, X i * (2 * X i * ψ a) := by
      simp only [rsqC, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  funext a
  have h2 : (C (3 / 2 : ℂ) : CPoly) * 2 = 3 := by rw [← map_ofNat (C : ℂ →+* CPoly) 2, ← map_mul, ← map_ofNat (C : ℂ →+* CPoly) 3]; norm_num
  rw [diracS_apply, diracS_apply]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, eulS_apply, e, smul_eq_C_mul]
  fin_cases a
  · simp only [Fin.zero_eta, slashBar_0, weylOp_0, weylOp_1, pderiv_mul, pd_rsqC]
    simp only [rsqC, Fin.sum_univ_four]
    linear_combination (2 * X 1 ^ 2 * ψ 0 + 2 * X 3 ^ 2 * ψ 0) * ic_sq
  · simp only [Fin.mk_one, slashBar_1, weylOp_0, weylOp_1, pderiv_mul, pd_rsqC]
    simp only [rsqC, Fin.sum_univ_four]
    linear_combination (2 * X 1 ^ 2 * ψ 1 + 2 * X 3 ^ 2 * ψ 1) * ic_sq

/-- **Weyl's equation in flat space is Dirac's on the sphere**, with the logarithm of the distance as the time: `(E + 3/2) ψ = diracS ψ`. -/
theorem weyl_iff_dirac (ψ : Spin) : weylOp ψ = 0 ↔ eulS ψ + (3 / 2 : ℂ) • ψ = diracS ψ := by
  rw [diracS_apply, eq_sub_iff_add_eq, add_comm (eulS ψ), add_eq_left]
  exact ⟨fun h => by rw [h, map_zero], fun h => slashBar_inj (by rw [h, map_zero])⟩

/-! ## 2. The modes -/

theorem hom_smul {l : ℕ} {p : CPoly} (c : ℂ) (h : p.IsHomogeneous l) : (c • p).IsHomogeneous l := by
  have := (isHomogeneous_C (Fin 4) c).mul h
  rwa [zero_add, ← smul_eq_C_mul] at this

theorem spinOp_hom {l m : ℕ} {q : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} {D : Fin 4 → CPoly →ₗ[ℂ] CPoly} (hD : ∀ μ (p : CPoly), p.IsHomogeneous l → (D μ p).IsHomogeneous m) {ψ : Spin}
    (h : ∀ a, (ψ a).IsHomogeneous l) (a : Fin 2) : (spinOp q D ψ a).IsHomogeneous m := by
  rw [spinOp_apply]
  exact IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.sum _ _ _ fun b _ => by rw [← smul_eq_C_mul]; exact hom_smul _ (hD μ _ (h b))

theorem weylOp_hom {l : ℕ} {ψ : Spin} (h : ∀ a, (ψ a).IsHomogeneous (l + 1)) : ∀ a, (weylOp ψ a).IsHomogeneous l := spinOp_hom (fun μ p hp => by simpa using hp.pderiv (i := μ)) h
theorem weylBar_hom {l : ℕ} {ψ : Spin} (h : ∀ a, (ψ a).IsHomogeneous (l + 1)) : ∀ a, (weylBar ψ a).IsHomogeneous l := spinOp_hom (fun μ p hp => by simpa using hp.pderiv (i := μ)) h
theorem slashBar_hom {l : ℕ} {ψ : Spin} (h : ∀ a, (ψ a).IsHomogeneous l) : ∀ a, (slashBar ψ a).IsHomogeneous (l + 1) :=
  spinOp_hom (fun μ p hp => by simpa [Nat.add_comm] using (isHomogeneous_X ℂ μ).mul hp) h

/-- The homogeneous solutions of degree `l` of an operator on spinors. -/
def solutions (W : Spin →ₗ[ℂ] Spin) (l : ℕ) : Submodule ℂ Spin where
  carrier := {ψ | (∀ a, (ψ a).IsHomogeneous l) ∧ W ψ = 0}
  zero_mem' := ⟨fun _ => isHomogeneous_zero _ _ _, map_zero _⟩
  add_mem' := fun h k => ⟨fun a => (h.1 a).add (k.1 a), by rw [map_add, h.2, k.2, add_zero]⟩
  smul_mem' := fun c _ h => ⟨fun a => hom_smul c (h.1 a), by rw [map_smul, h.2, smul_zero]⟩

/-- **The particles of degree `l`**: the solutions of Weyl's equation. -/
def weylPos (l : ℕ) : Submodule ℂ Spin := solutions weylOp l

/-- **The antiparticles**: `∑ q_μ* x_μ χ` with `χ` a solution of degree `l` of the adjoint equation. -/
def weylNeg (l : ℕ) : Submodule ℂ Spin := (solutions weylBar l).map slashBar

/-- **The frequency of a particle is `l + 3/2`.** -/
theorem dirac_pos {l : ℕ} {ψ : Spin} (h : ψ ∈ weylPos l) : diracS ψ = ((l : ℂ) + 3 / 2) • ψ := by
  rw [diracS_apply, h.2, map_zero, sub_zero, eulS_hom h.1]; module

theorem weyl_slash_sol {l : ℕ} {χ : Spin} (h : χ ∈ solutions weylBar l) : weylOp (slashBar χ) = (2 * (l : ℂ) + 4) • χ := funext fun a => by
  rw [weyl_slashBar, h.2, map_zero, Pi.zero_apply, sub_zero, eul_hom (h.1 a), Pi.smul_apply, smul_eq_C_mul, map_add, map_mul, map_ofNat, map_ofNat]; ring

/-- **The frequency of an antiparticle is `−(l + 3/2)`.** -/
theorem dirac_neg {l : ℕ} {ψ : Spin} (h : ψ ∈ weylNeg l) : diracS ψ = (-((l : ℂ) + 3 / 2)) • ψ := by
  obtain ⟨χ, hχ, rfl⟩ := h
  rw [diracS_apply, weyl_slash_sol hχ, eulS_hom (slashBar_hom hχ.1), map_smul]; push_cast; module

/-- **The wave equation**: `e^{−iωη} ψ` solves `i ψ' = diracS ψ` in conformal time exactly for `ω = l + 3/2` if `ψ` is a particle, and `ω = −(l + 3/2)` if it is an antiparticle. -/
theorem weyl_wave_iff {ψ : Spin} (h0 : ψ ≠ 0) {ν : ℝ} (h : diracS ψ = (ν : ℂ) • ψ) (ω : ℝ) :
    (∀ η : ℝ, (Complex.I * deriv (fun η : ℝ => Complex.exp (-(ω * η * Complex.I))) η) • ψ = Complex.exp (-(ω * η * Complex.I)) • diracS ψ) ↔ ω = ν := by
  have d : ∀ η : ℝ, deriv (fun η : ℝ => Complex.exp (-(ω * η * Complex.I))) η = -(ω * Complex.I) * Complex.exp (-(ω * η * Complex.I)) := fun η => by
    have h2 := (((Complex.ofRealCLM.hasDerivAt (x := η)).const_mul (ω : ℂ)).mul_const Complex.I).neg
    have h1 : HasDerivAt (fun η : ℝ => -((ω : ℂ) * η * Complex.I)) (-(ω * Complex.I)) η := (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => rfl)).congr_deriv (by simp)
    rw [h1.cexp.deriv]; ring
  have e : ∀ η : ℝ, Complex.I * (-(ω * Complex.I) * Complex.exp (-(ω * η * Complex.I))) = ω * Complex.exp (-(ω * η * Complex.I)) := fun η => by
    linear_combination -(ω * Complex.exp (-(ω * η * Complex.I))) * Complex.I_mul_I
  simp_rw [d, e, h, smul_smul]
  constructor
  · intro k
    have h1 := smul_left_injective ℂ h0 (k 0)
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, one_mul] at h1
    exact_mod_cast h1
  · rintro rfl η; rw [mul_comm]

/-! ## 3. The count -/

theorem finrank_homC (m : ℕ) : Module.finrank ℂ (homogeneousSubmodule (Fin 4) ℂ m) = (m + 3).choose m := by
  have e : homogeneousSubmodule (Fin 4) ℂ m = AddMonoidAlgebra.supported ℂ ℂ (homogeneousExponentFinset 4 m : Set (Fin 4 →₀ ℕ)) := by
    rw [homogeneousSubmodule_eq_finsupp_supported]
    congr 1
    ext d
    simp
  let E : homogeneousSubmodule (Fin 4) ℂ m ≃ₗ[ℂ] (HomogeneousExponent 4 m → ℂ) := (LinearEquiv.ofEq _ _ e).trans
    ((AddMonoidAlgebra.supportedEquivFinsupp (homogeneousExponentFinset 4 m : Set (Fin 4 →₀ ℕ))).trans (Finsupp.linearEquivFunOnFinite ℂ ℂ (HomogeneousExponent 4 m)))
  rw [E.finrank_eq, Module.finrank_pi, Fintype.card_coe, homogeneousExponentFinset_card]
  congr 1; omega

instance (m : ℕ) : FiniteDimensional ℂ (homogeneousSubmodule (Fin 4) ℂ m) := by
  refine Module.finite_of_finrank_pos ?_
  rw [finrank_homC]
  exact Nat.choose_pos (by omega)

/-- Homogeneous spinors. -/
abbrev HomSpin (l : ℕ) := Fin 2 → homogeneousSubmodule (Fin 4) ℂ l

/-- As polynomial spinors. -/
def coeSpin (l : ℕ) : HomSpin l →ₗ[ℂ] Spin := LinearMap.pi fun a => (homogeneousSubmodule (Fin 4) ℂ l).subtype ∘ₗ LinearMap.proj a

theorem finrank_homSpin (l : ℕ) : Module.finrank ℂ (HomSpin l) = 2 * (l + 3).choose l := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, finrank_homC, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

section count

variable (W W' : Spin →ₗ[ℂ] Spin) (h1 : ∀ {l : ℕ} {ψ : Spin}, (∀ a, (ψ a).IsHomogeneous (l + 1)) → ∀ a, (W ψ a).IsHomogeneous l)
  (h2 : ∀ {l : ℕ} {ψ : Spin}, (∀ a, (ψ a).IsHomogeneous (l + 1)) → ∀ a, (W' ψ a).IsHomogeneous l) (h3 : ∀ ψ, W (W' ψ) = fun a => lapC (ψ a))

/-- An operator of first order from degree `l + 1` to degree `l`. -/
def lower (l : ℕ) : HomSpin (l + 1) →ₗ[ℂ] HomSpin l := LinearMap.pi fun a => LinearMap.codRestrict _ (LinearMap.proj a ∘ₗ W ∘ₗ coeSpin (l + 1)) fun ψ => h1 (fun b => (ψ b).2) a

include h2 h3 in
theorem lower_surj (l : ℕ) : Function.Surjective (lower W h1 l) := fun χ => by
  choose φ hφ he using fun a => lapC_surj (χ a).2
  refine ⟨fun a => ⟨W' φ a, h2 hφ a⟩, funext fun a => Subtype.ext ?_⟩
  show W (W' φ) a = χ a
  rw [h3]; exact he a

/-- Its kernel are the solutions. -/
def solEquiv (l : ℕ) : LinearMap.ker (lower W h1 l) ≃ₗ[ℂ] solutions W (l + 1) := by
  refine LinearEquiv.ofBijective (LinearMap.codRestrict _ (coeSpin (l + 1) ∘ₗ (LinearMap.ker (lower W h1 l)).subtype) fun ψ => ?_) ⟨fun _ _ h => ?_, fun ψ => ?_⟩
  · exact ⟨fun a => (ψ.1 a).2, funext fun a => congrArg Subtype.val (congrFun (LinearMap.mem_ker.1 ψ.2) a)⟩
  · exact Subtype.ext (funext fun a => Subtype.ext (congrFun (congrArg Subtype.val h) a))
  · exact ⟨⟨fun a => ⟨ψ.1 a, ψ.2.1 a⟩, LinearMap.mem_ker.2 (funext fun a => Subtype.ext (congrFun ψ.2.2 a))⟩, rfl⟩

include h1 h2 h3 in
theorem solutions_count (h0 : ∀ ψ : Spin, (∀ a, (ψ a).IsHomogeneous 0) → W ψ = 0) (l : ℕ) : Module.finrank ℂ (solutions W l) = (l + 1) * (l + 2) := by
  cases l with
  | zero =>
    let E : HomSpin 0 ≃ₗ[ℂ] solutions W 0 := LinearEquiv.ofBijective (LinearMap.codRestrict _ (coeSpin 0) fun ψ => show coeSpin 0 ψ ∈ solutions W 0 from ⟨fun a => (ψ a).2, h0 _ fun a => (ψ a).2⟩)
      ⟨fun _ _ h => funext fun a => Subtype.ext (congrFun (congrArg Subtype.val h) a), fun ψ => ⟨fun a => ⟨ψ.1 a, ψ.2.1 a⟩, rfl⟩⟩
    rw [← E.finrank_eq, finrank_homSpin]; rfl
  | succ m =>
    have h := (lower W h1 m).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (lower_surj W W' h1 h2 h3 m), finrank_top, finrank_homSpin, finrank_homSpin, (solEquiv W h1 m).finrank_eq] at h
    have c1 : (m + 1 + 3).choose (m + 1) = (m + 3).choose m + (m + 3).choose (m + 1) := Nat.choose_succ_succ (m + 3) m
    have c2 : (m + 3).choose (m + 1) = (m + 3).choose 2 := (Nat.choose_symm_of_eq_add (show m + 3 = (m + 1) + 2 by ring))
    have c3 : 2 * (m + 3).choose 2 = (m + 1 + 1) * (m + 1 + 2) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (by rw [show m + 3 - 1 = m + 2 by omega, mul_comm]; exact (Nat.even_mul_succ_self (m + 2)).two_dvd), show m + 3 - 1 = m + 2 by omega]; ring
    rw [c1, c2] at h
    omega

end count

theorem pdc_const {p : CPoly} (hp : p.IsHomogeneous 0) (i : Fin 4) : pderiv i p = 0 := by
  have h := totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous (Fin 4)).2 hp)
  rw [h, pderiv_C]

theorem spinOp_const {q : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} (ψ : Spin) (h : ∀ a, (ψ a).IsHomogeneous 0) : spinOp q (fun μ => (pderiv μ).toLinearMap) ψ = 0 := funext fun a => by
  rw [spinOp_apply]
  exact Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun b _ => by
    rw [show (pderiv μ : Derivation ℂ CPoly CPoly).toLinearMap (ψ b) = pderiv μ (ψ b) from rfl, pdc_const (h b), mul_zero]

/-- **`(l + 1)(l + 2) = ν² − ¼` particles and as many antiparticles**, at the frequency `ν = l + 3/2`. -/
theorem weyl_count (l : ℕ) : Module.finrank ℂ (weylPos l) = (l + 1) * (l + 2) ∧ Module.finrank ℂ (weylNeg l) = (l + 1) * (l + 2) := by
  refine ⟨solutions_count weylOp weylBar weylOp_hom weylBar_hom weyl_bar spinOp_const l, ?_⟩
  rw [weylNeg, ← (Submodule.equivMapOfInjective slashBar slashBar_inj _).finrank_eq]
  exact solutions_count weylBar weylOp weylBar_hom weylOp_hom bar_weyl spinOp_const l

/-- **A Weyl fermion has `2(ν² − ¼)` modes at the frequency `ν = l + 3/2`.** -/
theorem fermion_count (l : ℕ) : ((Module.finrank ℂ (weylPos l) + Module.finrank ℂ (weylNeg l) : ℕ) : ℝ) = 2 * (((l : ℝ) + 3 / 2) ^ 2 - 1 / 4) := by
  rw [(weyl_count l).1, (weyl_count l).2]; push_cast; ring

/-! ## 4. There are no other modes -/

/-- A harmonic spinor is a particle and an antiparticle. -/
theorem har_spin_split {l : ℕ} {ψ : Spin} (h : ∀ a, (ψ a).IsHomogeneous l) (hl : ∀ a, lapC (ψ a) = 0) : ψ ∈ (⨆ l, weylPos l) ⊔ ⨆ l, weylNeg l := by
  cases l with
  | zero => exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem 0 ⟨h, spinOp_const ψ h⟩)
  | succ m =>
    have hc : (2 * (m : ℂ) + 4) ≠ 0 := by
      have : (0 : ℝ) < 2 * (m : ℝ) + 4 := by positivity
      exact_mod_cast this.ne'
    have h1 : weylOp ψ ∈ solutions weylBar m := ⟨weylOp_hom h, by rw [bar_weyl]; exact funext hl⟩
    set c := (2 * (m : ℂ) + 4)⁻¹ with hcd
    have e : ψ = (ψ - c • slashBar (weylOp ψ)) + c • slashBar (weylOp ψ) := by module
    rw [e]
    refine add_mem (Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (m + 1) ⟨fun a => (h a).sub (hom_smul c (slashBar_hom h1.1 a)), ?_⟩))
      (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem m (Submodule.smul_mem _ _ ⟨_, h1, rfl⟩)))
    rw [map_sub, map_smul, weyl_slash_sol h1, smul_smul, inv_mul_cancel₀ hc, one_smul, sub_self]

/-- **There are no other modes**: on the sphere every polynomial spinor is a sum of particles and antiparticles. -/
theorem weyl_complete (ψ : Spin) : ∃ φ ∈ (⨆ l, weylPos l) ⊔ ⨆ l, weylNeg l, ∀ x : Fin 4 → ℝ, ∑ i, x i ^ 2 = 1 → ∀ a, eval (fun i => (x i : ℂ)) (ψ a) = eval (fun i => (x i : ℂ)) (φ a) := by
  set M := (⨆ l, weylPos l) ⊔ ⨆ l, weylNeg l
  have one : ∀ (b : Fin 2) (q : Poly), q ∈ ⨆ l, Har l → (Pi.single b (toC q) : Spin) ∈ M := fun b q hq => by
    induction hq using Submodule.iSup_induction' with
    | mem l q hq =>
      obtain ⟨q1, q2⟩ := mem_har.1 hq
      refine har_spin_split (l := l) (fun a => ?_) fun a => ?_
      · rcases eq_or_ne a b with rfl | hne
        · rw [Pi.single_eq_same]; exact IsHomogeneous.map q1 _
        · rw [Pi.single_eq_of_ne hne]; exact isHomogeneous_zero _ _ _
      · rcases eq_or_ne a b with rfl | hne
        · rw [Pi.single_eq_same, toC_lap, q2, map_zero]
        · rw [Pi.single_eq_of_ne hne]; simp [lapC]
    | zero => rw [map_zero, Pi.single_zero]; exact zero_mem _
    | add q r _ _ h1 h2 => rw [map_add, Pi.single_add]; exact add_mem h1 h2
  have ev : ∀ (p : Poly) (x : Fin 4 → ℝ), eval (fun i => (x i : ℂ)) (toC p) = (eval x p : ℂ) := fun p x => by
    rw [toC, eval_map]
    exact (eval₂_comp_left (algebraMap ℝ ℂ) (RingHom.id ℝ) x p).symm
  choose a b hab using fun k => re_im (ψ k)
  choose p hp hps using fun k => har_dense (a k)
  choose q hq hqs using fun k => har_dense (b k)
  refine ⟨∑ k, ((Pi.single k (toC (p k)) : Spin) + Complex.I • (Pi.single k (toC (q k)) : Spin)), Submodule.sum_mem _ fun k _ => add_mem (one k _ (hp k)) (Submodule.smul_mem _ _ (one k _ (hq k))), fun x hx k => ?_⟩
  have e : (∑ k, ((Pi.single k (toC (p k)) : Spin) + Complex.I • (Pi.single k (toC (q k)) : Spin)) : Spin) k = toC (p k) + C Complex.I * toC (q k) := by
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.univ_sum_single, Finset.univ_sum_single, Pi.add_apply, Pi.smul_apply, smul_eq_C_mul]
  rw [e, hab k]
  simp only [map_add, map_mul, eval_C, ev, hps k x hx, hqs k x hx]

end RH.RadiationEntropy
