import Vendor.Whole.Dec23.RotorLeeYang.SphereGrace

/-!
# Integrating out the spins one by one

`weight ε ζ M Y` is the polynomial weight `∏_{x ≠ y} (Y_x₀ Y_y₀ + ε_xy Y_x·Y_y)^M ∏_x (Y_x₀ + ζ_x Y_x₁)^M` of vectors `Y_x` of `ℂ^{D+1}`,
and `dil r` the linear map that takes `conePt q` to `conePt (r q)`.

* `isH_integral`: an integral of homogeneous polynomials of degree `N` depending continuously on a parameter is one;
* `spins_integral_ne_zero`: a function that is a homogeneous polynomial in each variable separately (`SepH`), with no zero on the cone
  over the ball, has a non-zero integral over all spins after the dilation by `r < 1`;
* `weight_integral_ne_zero`: for `0 ≤ ε ≤ 1`, `Re ζ ≥ 0` and `0 ≤ r < 1` the integral of the weight, dilated by `r`, over all spins
  is not zero.

Why it is here: these weights tend to the Boltzmann weight of rotors as `r → 1` and `M → ∞`.
-/

set_option autoImplicit false

namespace RH.RotorLeeYang

open MvPolynomial Filter Topology MeasureTheory

variable {m : ℕ}

/-! ## Homogeneous polynomial functions -/

/-- `f` is a polynomial function, homogeneous of degree `N`. -/
def IsH (N : ℕ) (f : (Idx m → ℂ) → ℂ) : Prop := ∃ F : MvPolynomial (Idx m) ℂ, F.IsHomogeneous N ∧ ∀ Y, f Y = eval Y F

theorem isH_const (a : ℂ) : IsH (m := m) 0 fun _ => a := ⟨C a, isHomogeneous_C _ _, fun _ => by simp⟩

theorem isH_coord (o : Idx m) : IsH (m := m) 1 fun Y => Y o := ⟨X o, isHomogeneous_X _ _, fun _ => by simp⟩

theorem IsH.mul {N K : ℕ} {f g : (Idx m → ℂ) → ℂ} (hf : IsH N f) (hg : IsH K g) : IsH (N + K) fun Y => f Y * g Y := by
  obtain ⟨F, hF, h1⟩ := hf
  obtain ⟨G, hG, h2⟩ := hg
  exact ⟨F * G, hF.mul hG, fun Y => by simp only [h1, h2, map_mul]⟩

theorem IsH.add {N : ℕ} {f g : (Idx m → ℂ) → ℂ} (hf : IsH N f) (hg : IsH N g) : IsH N fun Y => f Y + g Y := by
  obtain ⟨F, hF, h1⟩ := hf
  obtain ⟨G, hG, h2⟩ := hg
  exact ⟨F + G, hF.add hG, fun Y => by simp only [h1, h2, map_add]⟩

theorem IsH.const_mul {N : ℕ} {f : (Idx m → ℂ) → ℂ} (hf : IsH N f) (a : ℂ) : IsH N fun Y => a * f Y := by
  simpa using (isH_const (m := m) a).mul hf

theorem IsH.sum {ι : Type*} (S : Finset ι) {N : ℕ} {f : ι → (Idx m → ℂ) → ℂ} (hf : ∀ i ∈ S, IsH N (f i)) :
    IsH N fun Y => ∑ i ∈ S, f i Y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, isHomogeneous_zero _ _ _, fun _ => by simp⟩
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem IsH.prod {ι : Type*} (S : Finset ι) {N : ι → ℕ} {f : ι → (Idx m → ℂ) → ℂ} (hf : ∀ i ∈ S, IsH (N i) (f i)) :
    IsH (∑ i ∈ S, N i) fun Y => ∏ i ∈ S, f i Y := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isH_const (m := m) 1
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem IsH.pow {N : ℕ} {f : (Idx m → ℂ) → ℂ} (hf : IsH N f) (k : ℕ) : IsH (N * k) fun Y => f Y ^ k := by
  obtain ⟨F, hF, h1⟩ := hf
  exact ⟨F ^ k, hF.pow k, fun Y => by simp only [h1, map_pow]⟩

/-- Coordinates of a homogeneous polynomial are combinations of its values. -/
theorem coord_of_values {N n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] homogeneousSubmodule (Idx m) ℂ N) (k : Fin n) :
    ∃ c : (Idx m → ℂ) →₀ ℂ, ∀ x : Fin n → ℂ, x k = c.sum fun Y a => a * eval Y (poly e x) := by
  let ev : (Idx m → ℂ) → Module.Dual ℂ (Fin n → ℂ) := fun Y =>
    { toFun := fun x => eval Y (poly e x), map_add' := fun x y => by rw [poly_add, map_add],
      map_smul' := fun a x => by rw [poly_smul, smul_eval]; rfl }
  have htop : Submodule.span ℂ (Set.range ev) = ⊤ := by
    by_contra h
    obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    apply hφ
    obtain ⟨x, rfl⟩ := (Module.evalEquiv ℂ (Fin n → ℂ)).surjective φ
    have hx : poly e x = 0 := by
      refine MvPolynomial.funext fun Y => ?_
      have := hker (Submodule.subset_span ⟨Y, rfl⟩)
      rw [LinearMap.mem_ker] at this
      simpa [ev] using this
    have hx0 : x = 0 := by
      apply poly_inj e; rw [hx]; simpa using (poly_smul e 0 0).symm
    rw [hx0, map_zero]
  have hk : (LinearMap.proj k : Module.Dual ℂ (Fin n → ℂ)) ∈ Submodule.span ℂ (Set.range ev) := by rw [htop]; trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hk
  refine ⟨c, fun x => ?_⟩
  have := congrArg (fun L : Module.Dual ℂ (Fin n → ℂ) => L x) hc
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply] at this
  rw [← this]; rfl

/-- **Integrals of homogeneous polynomials.** -/
theorem isH_integral {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    [SecondCountableTopology Θ] {μ : Measure Θ} [IsFiniteMeasure μ] {N : ℕ} {f : Θ → (Idx m → ℂ) → ℂ} (hf : ∀ θ, IsH N (f θ))
    (hc : ∀ Y, Continuous fun θ => f θ Y) : IsH N fun Y => ∫ θ, f θ Y ∂μ := by
  haveI : Module.Finite ℂ (homogeneousSubmodule (Idx m) ℂ N) := Module.Finite.iff_fg.2 (homogeneousSubmodule_fg (Idx m) ℂ N)
  let e : (Fin (Module.finrank ℂ (homogeneousSubmodule (Idx m) ℂ N)) → ℂ) ≃ₗ[ℂ] homogeneousSubmodule (Idx m) ℂ N :=
    (Module.finBasis ℂ (homogeneousSubmodule (Idx m) ℂ N)).equivFun.symm
  have hx : ∀ θ, ∃ x, ∀ Y, f θ Y = eval Y (poly e x) := by
    intro θ
    obtain ⟨F, hF, h⟩ := hf θ
    obtain ⟨x, hx⟩ := poly_symm e hF
    exact ⟨x, fun Y => by rw [hx, h]⟩
  choose x hx using hx
  have hxc : ∀ k, Continuous fun θ => x θ k := by
    intro k
    obtain ⟨c, hc'⟩ := coord_of_values e k
    simp only [hc', Finsupp.sum, ← hx]
    exact continuous_finset_sum _ fun Y _ => continuous_const.mul (hc Y)
  have hint : ∀ {g : Θ → ℂ}, Continuous g → Integrable g μ := fun hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨poly e fun k => ∫ θ, x θ k ∂μ, poly_hom e _, fun Y => ?_⟩
  rw [poly_expand, map_sum]
  simp only [smul_eval]
  have h1 : ∀ θ, f θ Y = ∑ k, x θ k * eval Y (poly e (Pi.single k 1)) := fun θ => by
    rw [hx, poly_expand, map_sum]; simp only [smul_eval]
  simp only [h1]
  have h2 : ∀ k, Integrable (fun θ => x θ k * eval Y (poly e (Pi.single k 1))) μ := fun k => hint ((hxc k).mul continuous_const)
  rw [integral_finset_sum _ fun k _ => h2 k]
  exact Finset.sum_congr rfl fun k _ => integral_mul_const _ _

/-! ## The dilation -/

/-- The linear map with `dil r (conePt q) = conePt (r q)`. -/
noncomputable def dil (r : ℂ) (Y : Idx m → ℂ) : Idx m → ℂ := fun o =>
  o.elim ((Y none + Y (some 0)) / 2 + r ^ 2 * ((Y none - Y (some 0)) / 2))
    (Fin.cons ((Y none + Y (some 0)) / 2 - r ^ 2 * ((Y none - Y (some 0)) / 2)) fun i => r * Y (some i.succ))

theorem dil_conePt (r : ℂ) (q : Fin (m + 1) → ℂ) : dil r (conePt q) = conePt (r • q) := by
  have h : qq (r • q) = r ^ 2 * qq q := by simp [qq, mul_pow, Finset.mul_sum]
  funext o
  rcases o with _ | j
  · simp [dil, h]
  · refine Fin.cases ?_ (fun i => ?_) j
    · simp [dil, h]
    · simp [dil]; ring

theorem dil_one (Y : Idx m → ℂ) : dil 1 Y = Y := by
  funext o
  rcases o with _ | j
  · simp [dil]; ring
  · refine Fin.cases ?_ (fun i => ?_) j
    · simp [dil]; ring
    · simp [dil]

theorem isH_dil (r : ℂ) (o : Idx m) : IsH (m := m) 1 fun Y => dil r Y o := by
  have h : ∀ a b : ℂ, IsH (m := m) 1 fun Y => a * Y none + b * Y (some 0) := fun a b =>
    ((isH_coord none).const_mul a).add ((isH_coord (some 0)).const_mul b)
  rcases o with _ | j
  · obtain ⟨F, hF, h1⟩ := h ((1 + r ^ 2) / 2) ((1 - r ^ 2) / 2)
    exact ⟨F, hF, fun Y => by rw [← h1]; simp only [dil, Option.elim]; ring⟩
  · refine Fin.cases ?_ (fun i => ?_) j
    · obtain ⟨F, hF, h1⟩ := h ((1 - r ^ 2) / 2) ((1 + r ^ 2) / 2)
      exact ⟨F, hF, fun Y => by rw [← h1]; simp only [dil, Option.elim, Fin.cons_zero]; ring⟩
    · exact (isH_coord (some i.succ)).const_mul r

theorem continuous_dil : Continuous fun p : ℂ × (Idx m → ℂ) => dil p.1 p.2 := by
  refine continuous_pi fun o => ?_
  rcases o with _ | j
  · simp only [dil, Option.elim]; fun_prop
  · refine Fin.cases ?_ (fun i => ?_) j
    · simp only [dil, Option.elim, Fin.cons_zero]; fun_prop
    · simp only [dil, Option.elim, Fin.cons_succ]; fun_prop

/-! ## The weights -/

/-- The pair factor. -/
def pairW (ε : ℝ) (A B : Idx m → ℂ) : ℂ := A none * B none + ε * ∑ j, A (some j) * B (some j)

/-- The field factor. -/
def fieldW (ζ : ℂ) (A : Idx m → ℂ) : ℂ := A none + ζ * A (some 0)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The polynomial weight. -/
noncomputable def weight (ε : V → V → ℝ) (ζ : V → ℂ) (M : ℕ) (Y : V → Idx m → ℂ) : ℂ :=
  (∏ x, ∏ y, if x = y then 1 else pairW (ε x y) (Y x) (Y y)) ^ M * (∏ x, fieldW (ζ x) (Y x)) ^ M

theorem weight_ne_zero {ε : V → V → ℝ} (h0 : ∀ x y, 0 ≤ ε x y) (h1 : ∀ x y, ε x y ≤ 1) {ζ : V → ℂ} (hζ : ∀ x, 0 ≤ (ζ x).re)
    (M : ℕ) {q : V → Fin (m + 1) → ℂ} (hq : ∀ x, Ball (q x)) : weight ε ζ M (fun x => conePt (q x)) ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun x _ => Finset.prod_ne_zero_iff.2 fun y _ => ?_))
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun x _ => cone_field_ne_zero (hq x) (hζ x)))
  by_cases hxy : x = y
  · rw [if_pos hxy]; exact one_ne_zero
  · rw [if_neg hxy]; exact cone_pair_ne_zero (hq x) (hq y) (h0 x y) (h1 x y)

/-- `Φ` is a homogeneous polynomial in each variable separately, of a degree that does not depend on the others. -/
def SepH (Φ : (V → Idx m → ℂ) → ℂ) : Prop := ∀ x₀, ∃ N, ∀ Z : V → Idx m → ℂ, IsH N fun Y => Φ (Function.update Z x₀ Y)

theorem SepH.const (a : ℂ) : SepH (V := V) (m := m) fun _ => a := fun _ => ⟨0, fun _ => isH_const a⟩

theorem SepH.mul {Φ Ψ : (V → Idx m → ℂ) → ℂ} (h1 : SepH Φ) (h2 : SepH Ψ) : SepH fun Y => Φ Y * Ψ Y := fun x₀ => by
  obtain ⟨N, hN⟩ := h1 x₀
  obtain ⟨K, hK⟩ := h2 x₀
  exact ⟨N + K, fun Z => (hN Z).mul (hK Z)⟩

theorem SepH.pow {Φ : (V → Idx m → ℂ) → ℂ} (h : SepH Φ) (k : ℕ) : SepH fun Y => Φ Y ^ k := fun x₀ => by
  obtain ⟨N, hN⟩ := h x₀
  exact ⟨N * k, fun Z => (hN Z).pow k⟩

theorem SepH.prod {ι : Type*} (S : Finset ι) {Φ : ι → (V → Idx m → ℂ) → ℂ} (h : ∀ i ∈ S, SepH (Φ i)) :
    SepH fun Y => ∏ i ∈ S, Φ i Y := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using SepH.const (V := V) (m := m) 1
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A linear function of one of the variables. -/
theorem SepH.lin {f : (Idx m → ℂ) → ℂ} (hf : IsH 1 f) (x : V) : SepH fun Y => f (Y x) := fun x₀ => by
  by_cases hx : x = x₀
  · subst hx; exact ⟨1, fun Z => by simpa only [Function.update_self] using hf⟩
  · exact ⟨0, fun Z => by simpa only [Function.update_of_ne hx] using isH_const (f (Z x))⟩

theorem isH_pairW_left (ε : ℝ) (B : Idx m → ℂ) : IsH 1 fun A => pairW ε A B := by
  refine IsH.add ?_ (IsH.const_mul (IsH.sum _ fun j _ => ?_) _)
  · simpa only [mul_comm (B none)] using (isH_coord none).const_mul (B none)
  · simpa only [mul_comm (B (some j))] using (isH_coord (some j)).const_mul (B (some j))

theorem isH_pairW_right (ε : ℝ) (A : Idx m → ℂ) : IsH 1 fun B => pairW ε A B :=
  IsH.add ((isH_coord none).const_mul _) (IsH.const_mul (IsH.sum _ fun j _ => (isH_coord (some j)).const_mul _) _)

theorem SepH.pair (ε : ℝ) {x y : V} (hxy : x ≠ y) : SepH (m := m) fun Y => pairW ε (Y x) (Y y) := fun x₀ => by
  by_cases hx : x = x₀
  · subst hx
    exact ⟨1, fun Z => by simpa only [Function.update_self, Function.update_of_ne hxy.symm] using isH_pairW_left ε (Z y)⟩
  · by_cases hy : y = x₀
    · subst hy
      exact ⟨1, fun Z => by simpa only [Function.update_self, Function.update_of_ne hx] using isH_pairW_right ε (Z x)⟩
    · exact ⟨0, fun Z => by simpa only [Function.update_of_ne hx, Function.update_of_ne hy] using isH_const (pairW ε (Z x) (Z y))⟩

theorem SepH.pairs (ε : V → V → ℝ) : SepH (m := m) fun Y => ∏ x, ∏ y, if x = y then 1 else pairW (ε x y) (Y x) (Y y) :=
  SepH.prod _ fun x _ => SepH.prod _ fun y _ => by
    by_cases hxy : x = y
    · simp only [if_pos hxy]; exact SepH.const 1
    · simp only [if_neg hxy]; exact SepH.pair _ hxy

theorem SepH.weight (ε : V → V → ℝ) (ζ : V → ℂ) (M : ℕ) : SepH (m := m) (weight ε ζ M) :=
  ((SepH.pairs ε).pow M).mul ((SepH.prod _ fun x _ => SepH.lin ((isH_coord none).add ((isH_coord (some 0)).const_mul _)) x).pow M)

/-- Homogeneity is preserved by the dilation. -/
theorem IsH.comp_dil {N : ℕ} {f : (Idx m → ℂ) → ℂ} (hf : IsH N f) (r : ℂ) : IsH N fun Y => f (dil r Y) := by
  obtain ⟨F, hF, h1⟩ := hf
  choose G hG h2 using fun o => isH_dil (m := m) r o
  refine ⟨eval₂ C G F, by simpa using hF.eval₂ C G (fun a => isHomogeneous_C _ a) hG, fun Y => ?_⟩
  have e : (eval Y).comp (eval₂Hom C G) = eval (dil r Y) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro o; simpa using (h2 o Y).symm
  simp only [h1]
  exact (congrArg (fun g : MvPolynomial (Idx m) ℂ →+* ℂ => g F) e).symm

theorem continuous_pairW : Continuous fun p : ℝ × (Idx m → ℂ) × (Idx m → ℂ) => pairW p.1 p.2.1 p.2.2 := by unfold pairW; fun_prop

theorem continuous_weight {X : Type*} [TopologicalSpace X] (ε : V → V → ℝ) {ζ : X → V → ℂ} (hζ : Continuous ζ) (M : ℕ)
    {Y : X → V → Idx m → ℂ} (hY : ∀ x, Continuous fun p => Y p x) : Continuous fun p => weight ε (ζ p) M (Y p) := by
  refine ((continuous_finset_prod _ fun x _ => continuous_finset_prod _ fun y _ => ?_).pow _).mul
    ((continuous_finset_prod _ fun x _ => ?_).pow _)
  · by_cases hxy : x = y
    · simp only [if_pos hxy]; exact continuous_const
    · simp only [if_neg hxy]
      exact continuous_pairW.comp (continuous_const.prodMk ((hY x).prodMk (hY y)))
  · have h1 := hY x
    have h2 : Continuous fun p => ζ p x := (continuous_apply x).comp hζ
    unfold fieldW
    exact ((continuous_apply none).comp h1).add (h2.mul ((continuous_apply (some 0)).comp h1))

/-! ## One spin at a time -/

/-- The product measure of the spins. -/
noncomputable abbrev spins (V : Type) [Fintype V] (m : ℕ) : Measure (V → Rotor m) := Measure.pi fun _ => rotorMeasure m

instance : IsProbabilityMeasure (spins V m) := by unfold spins; infer_instance

theorem integrable_spins {f : (V → Rotor m) → ℂ} (hf : Continuous f) : Integrable f (spins V m) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Integrating over one spin separately. -/
theorem integral_update {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E] {f : (V → Rotor m) → E}
    (hf : Continuous f) (x : V) :
    ∫ s, f s ∂spins V m = ∫ t, ∫ s, f (Function.update s x t) ∂spins V m ∂rotorMeasure m := by
  have hcont : Continuous fun p : (V → Rotor m) × Rotor m => Function.update p.1 x p.2 := continuous_fst.update x continuous_snd
  have hmap : ((spins V m).prod (rotorMeasure m)).map (fun p => Function.update p.1 x p.2) = spins V m := by
    symm
    refine Measure.pi_eq fun E hE => ?_
    rw [Measure.map_apply hcont.measurable (MeasurableSet.univ_pi hE)]
    have hset : (fun p : (V → Rotor m) × Rotor m => Function.update p.1 x p.2) ⁻¹' (Set.univ.pi E)
        = (Set.univ.pi fun y => if y = x then Set.univ else E y) ×ˢ E x := by
      ext ⟨s, t⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
      constructor
      · intro h
        refine ⟨fun y => ?_, by simpa using h x⟩
        by_cases hy : y = x
        · simp [hy]
        · simpa [hy] using h y
      · rintro ⟨h1, h2⟩ y
        by_cases hy : y = x
        · subst hy; simpa using h2
        · simpa [hy] using h1 y
    rw [hset, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
      ← Finset.mul_prod_erase _ (fun y => rotorMeasure m (E y)) (Finset.mem_univ x)]
    have : ∏ y ∈ Finset.univ.erase x, rotorMeasure m (if y = x then Set.univ else E y) = ∏ y ∈ Finset.univ.erase x, rotorMeasure m (E y) :=
      Finset.prod_congr rfl fun y hy => by rw [if_neg (Finset.ne_of_mem_erase hy)]
    rw [this, if_pos rfl, measure_univ, one_mul, mul_comm]
  conv_lhs => rw [← hmap]
  haveI h1 : IsFiniteMeasure (spins V m) := IsZeroOrProbabilityMeasure.toIsFiniteMeasure _
  haveI h2 : SigmaFinite (spins V m) := IsFiniteMeasure.toSigmaFinite _
  haveI : SFinite (spins V m) := inferInstance
  have hi : Integrable (fun p : (V → Rotor m) × Rotor m => f (Function.update p.1 x p.2)) ((spins V m).prod (rotorMeasure m)) :=
    (hf.comp hcont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_map hcont.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod_symm _ hi

/-- **Integrating out the spins one by one**: a function that is a homogeneous polynomial in each variable, with no zero when all are on
the cone over the open ball, has a non-zero integral over all spins after a dilation by `r < 1`. -/
theorem spins_integral_ne_zero {Φ : (V → Idx m → ℂ) → ℂ} (hc : Continuous Φ) (hS : SepH Φ)
    (hne : ∀ q : V → Fin (m + 1) → ℂ, (∀ x, Ball (q x)) → Φ (fun x => conePt (q x)) ≠ 0) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ s : V → Rotor m, Φ (fun x => dil r (one1 (s x))) ∂spins V m ≠ 0 := by
  classical
  let Y : Finset V → (V → Fin (m + 1) → ℂ) → (V → Rotor m) → V → Idx m → ℂ := fun A q s x => if x ∈ A then one1 (s x) else conePt (q x)
  have hY : ∀ A q x, Continuous fun s => Y A q s x := by
    intro A q x
    by_cases hx : x ∈ A
    · simp only [Y, if_pos hx]; exact continuous_one1.comp (continuous_apply x)
    · simp only [Y, if_neg hx]; exact continuous_const
  have hdil : ∀ {X : Type} [TopologicalSpace X] {u : X → Idx m → ℂ}, Continuous u → Continuous fun p => dil (r : ℂ) (u p) :=
    fun hu => continuous_dil.comp (continuous_const.prodMk hu)
  have key : ∀ A : Finset V, ∀ q : V → Fin (m + 1) → ℂ, (∀ x, CBall (q x)) →
      ∫ s, Φ (fun x => dil (r : ℂ) (Y A q s x)) ∂spins V m ≠ 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro q hq
      simp only [Y, Finset.notMem_empty, if_false, dil_conePt, integral_const, probReal_univ, one_smul]
      refine hne _ fun x => ?_
      have hw : eunorm (0 : Fin (m + 1) → ℂ) < 1 / 3 := by simp [eunorm]
      have := ball_mix (hq x) hw (ε := 1 - r) (by linarith) (by linarith)
      simpa using this
    | insert x₀ A hx₀ ih =>
      intro q hq
      obtain ⟨N, hN⟩ := hS x₀
      have hupd : ∀ s Z, (fun x => dil (r : ℂ) (Function.update (Y A q s) x₀ Z x))
          = Function.update (fun x => dil (r : ℂ) (Y A q s x)) x₀ (dil (r : ℂ) Z) := by
        intro s Z; funext x
        by_cases hx : x = x₀
        · subst hx; simp
        · simp [Function.update_of_ne hx]
      have hIsH : ∀ s, IsH N fun Z => Φ fun x => dil (r : ℂ) (Function.update (Y A q s) x₀ Z x) := by
        intro s
        simp only [hupd]
        exact (hN fun x => dil (r : ℂ) (Y A q s x)).comp_dil r
      have hfc : ∀ Z, Continuous fun s => Φ fun x => dil (r : ℂ) (Function.update (Y A q s) x₀ Z x) := by
        intro Z
        refine hc.comp (continuous_pi fun x => hdil ?_)
        by_cases hx : x = x₀
        · subst hx; simp only [Function.update_self]; exact continuous_const
        · simp only [Function.update_of_ne hx]; exact hY A q x
      obtain ⟨P, hP, hPe⟩ := isH_integral (μ := spins V m) hIsH hfc
      have hzf : ∀ q', CBall q' → eval (conePt q') P ≠ 0 := by
        intro q' hq'
        rw [← hPe]
        have := ih (Function.update q x₀ q') (fun x => by
          by_cases hx : x = x₀
          · subst hx; rw [Function.update_self]; exact hq'
          · rw [Function.update_of_ne hx]; exact hq x)
        convert this using 5 with s x
        by_cases hx : x = x₀
        · subst hx; simp [Y, hx₀]
        · simp [Y, Function.update_of_ne hx]
      have hm := grace' hP hzf
      have hcont : Continuous fun s => Φ fun x => dil (r : ℂ) (Y (insert x₀ A) q s x) := hc.comp (continuous_pi fun x => hdil (hY _ _ x))
      rw [integral_update hcont x₀]
      convert hm using 1
      unfold mean
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only
      rw [← hPe]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only
      congr 1
      funext x
      congr 1
      by_cases hx : x = x₀
      · subst hx; simp [Y]
      · simp [Y, Function.update_of_ne hx, hx]
  have h := key Finset.univ (fun _ => 0) fun _ => by
    have : (0 : Fin (m + 1) → ℂ) = axis 0 := by funext i; simp [axis]
    rw [this]; exact (ball_axis (by simp)).cball
  simpa [Y] using h

/-- **The integral of the dilated weight over all spins is not zero.** -/
theorem weight_integral_ne_zero {ε : V → V → ℝ} (h0 : ∀ x y, 0 ≤ ε x y) (h1 : ∀ x y, ε x y ≤ 1) {ζ : V → ℂ}
    (hζ : ∀ x, 0 ≤ (ζ x).re) {M : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ s : V → Rotor m, weight ε ζ M (fun x => dil r (one1 (s x))) ∂spins V m ≠ 0 :=
  spins_integral_ne_zero (continuous_weight (X := V → Idx m → ℂ) ε continuous_const M fun x => continuous_apply x)
    (SepH.weight ε ζ M) (fun _ hq => weight_ne_zero h0 h1 hζ M hq) hr0 hr1

end RH.RotorLeeYang
