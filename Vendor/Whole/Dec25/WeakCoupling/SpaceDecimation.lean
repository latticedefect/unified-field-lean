import Vendor.Whole.Dec25.WeakCoupling.BondMove
import Vendor.Whole.Dec23.TransferOperator.SlabWeight

/-!
# The bond-moved lattice is the lattice of half the side with the weight of the Migdal–Kadanoff step

`Y` is a finite set of sites with four commuting shifts and `Dbl Y` the lattice with every link cut in two.

* `ovr_mp`: links put in place of a block of links of a product Haar configuration give product Haar measure again.
* `face_integral`: the four small faces of one face of `Y`, with the weight `u`, integrated over the four links inside, are
  `(u * u) * (u * u)` at the holonomy of the face.
* **`decimation`**: `partW ω (doubled) move = partW (mkStep ω) (Y) 1`, exactly.
* **`partW_le_mkStep`**: with `bondMove_le`, `partW ω (doubled) 1 ≤ partW (mkStep ω) (Y) 1`: the partition function of the fine lattice with
  the weight `ω` is at most that of the lattice of half the side with the weight `mkStep ω`. For any `PlaqWeight 2`.

This is the one-sided bound of the Migdal–Kadanoff recursion, on a partition function. It is not a bound of a gap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.WeakCoupling

open MeasureTheory StatementsV3 Filter Topology RH.HurwitzGauge RH.OneBox

/-! ## A block of links resampled -/

section resample

open Classical in
/-- The configuration `c` on the links `ι k`, `U` on the others. -/
def ovr {I K : Type} (ι : K → I) (U : I → SUN 2) (c : K → SUN 2) : I → SUN 2 :=
  fun i => if h : ∃ k, ι k = i then c h.choose else U i

variable {I K : Type} [Fintype I] [Fintype K] {ι : K → I}

theorem ovr_in (hι : Function.Injective ι) (U : I → SUN 2) (c : K → SUN 2) (k : K) : ovr ι U c (ι k) = c k := by
  have h : ∃ k', ι k' = ι k := ⟨k, rfl⟩
  unfold ovr
  rw [dif_pos h, hι h.choose_spec]

theorem ovr_out (U : I → SUN 2) (c : K → SUN 2) {i : I} (h : ∀ k, ι k ≠ i) : ovr ι U c i = U i := by
  unfold ovr
  rw [dif_neg (not_exists.2 h)]

theorem continuous_ovr : Continuous fun p : (I → SUN 2) × (K → SUN 2) => ovr ι p.1 p.2 := by
  refine continuous_pi fun i => ?_
  unfold ovr
  split_ifs with h
  · exact (continuous_apply _).comp continuous_snd
  · exact (continuous_apply _).comp continuous_fst

/-- Product Haar measure. -/
abbrev hM (I : Type) [Fintype I] : Measure (I → SUN 2) := Measure.pi fun _ : I => sunHaar 2

open Classical in
theorem ovr_mp (hι : Function.Injective ι) :
    MeasurePreserving (fun p : (I → SUN 2) × (K → SUN 2) => ovr ι p.1 p.2) ((hM I).prod (hM K)) (hM I) := by
  refine ⟨continuous_ovr.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply continuous_ovr.measurable (MeasurableSet.univ_pi hs)]
  have e : (fun p : (I → SUN 2) × (K → SUN 2) => ovr ι p.1 p.2) ⁻¹' Set.pi Set.univ s =
      (Set.pi Set.univ fun i => if ∃ k, ι k = i then Set.univ else s i) ×ˢ (Set.pi Set.univ fun k => s (ι k)) := by
    ext ⟨U, c⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun k => ?_⟩
      · split_ifs with hi
        · trivial
        · have := h i
          rwa [ovr_out U c (not_exists.1 hi)] at this
      · have := h (ι k)
        rwa [ovr_in hι] at this
    · rintro ⟨h1, h2⟩ i
      by_cases hi : ∃ k, ι k = i
      · obtain ⟨k, rfl⟩ := hi
        rw [ovr_in hι]; exact h2 k
      · rw [ovr_out U c (not_exists.1 hi)]
        have := h1 i
        rwa [if_neg hi] at this
  rw [e, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  have h1 : ∏ i, sunHaar 2 (if ∃ k, ι k = i then Set.univ else s i) =
      ∏ i ∈ Finset.univ.filter (fun i => ¬ ∃ k, ι k = i), sunHaar 2 (s i) := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : ∃ k, ι k = i
    · rw [if_pos hi, if_neg (not_not.2 hi), measure_univ]
    · rw [if_neg hi, if_pos hi]
  have h2 : ∏ k, sunHaar 2 (s (ι k)) = ∏ i ∈ Finset.univ.filter (fun i => ∃ k, ι k = i), sunHaar 2 (s i) := by
    rw [← Finset.prod_image (s := Finset.univ) (g := ι) (f := fun i => sunHaar 2 (s i)) fun a _ b _ h => hι h]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i; simp
  rw [h1, h2, mul_comm, Finset.prod_filter_mul_prod_filter_not]

theorem int_hM {F : (I → SUN 2) → ℝ} (hF : Continuous F) : Integrable F (hM I) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- An integral over all links, with a block integrated first. -/
theorem integral_ovr (hι : Function.Injective ι) {F : (I → SUN 2) → ℝ} (hF : Continuous F) :
    ∫ U, F U ∂hM I = ∫ U, ∫ c, F (ovr ι U c) ∂hM K ∂hM I := by
  have hc := hF.comp (continuous_ovr (ι := ι))
  rw [← (ovr_mp hι).map_eq, integral_map (ovr_mp hι).measurable.aemeasurable hF.aestronglyMeasurable, (ovr_mp hι).map_eq]
  exact integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

end resample

/-! ## One face -/

theorem conv_glue (τ : PlaqWeight 2) (a b : SUN 2) : ∫ c, τ.w (a * c⁻¹) * τ.w (c * b) ∂sunHaar 2 = (convW τ).w (a * b) := by
  rw [convW_w, ← integral_inv_eq_self (fun g => τ.w g * τ.w (g⁻¹ * (a * b))),
    ← integral_mul_right_eq_self (fun g => τ.w g⁻¹ * τ.w (g⁻¹⁻¹ * (a * b))) a⁻¹]
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  show _ = τ.w (c * a⁻¹)⁻¹ * τ.w ((c * a⁻¹)⁻¹⁻¹ * (a * b))
  rw [show (c * a⁻¹)⁻¹ = a * c⁻¹ by group, show (a * c⁻¹)⁻¹ * (a * b) = c * b by group]

theorem w_comm (τ : PlaqWeight 2) (a b : SUN 2) : τ.w (a * b) = τ.w (b * a) := by
  rw [← τ.conj a (b * a)]; congr 1; group

theorem swap2 {F : SUN 2 × SUN 2 → ℝ} (hF : Continuous F) :
    ∫ x, ∫ y, F (x, y) ∂sunHaar 2 ∂sunHaar 2 = ∫ y, ∫ x, F (x, y) ∂sunHaar 2 ∂sunHaar 2 :=
  integral_integral_swap (f := fun x y => F (x, y)) (RH.SpectralWeight.int_cont _ hF)

/-- The weights of the four small faces of one face. -/
def quad (u : PlaqWeight 2) (A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ : SUN 2) (c : Fin 4 → SUN 2) : ℝ :=
  u.w (A₀ * c 0 * (c 1)⁻¹ * D₀⁻¹) * u.w (A₁ * B₀ * (c 2)⁻¹ * (c 0)⁻¹) *
    (u.w (c 1 * c 3 * C₀⁻¹ * D₁⁻¹) * u.w (c 2 * B₁ * C₁⁻¹ * (c 3)⁻¹))

set_option maxHeartbeats 1600000 in
/-- **The four small faces glued.** -/
theorem face_integral (u : PlaqWeight 2) (A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ : SUN 2) :
    ∫ c, quad u A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ c ∂hM (Fin 4) =
      (convW (convW u)).w (A₀ * A₁ * (B₀ * B₁) * (C₀ * C₁)⁻¹ * (D₀ * D₁)⁻¹) := by
  have cq : Continuous (quad u A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁) := by
    unfold quad
    refine ((u.cont.comp ?_).mul (u.cont.comp ?_)).mul ((u.cont.comp ?_).mul (u.cont.comp ?_)) <;> fun_prop
  have cons : ∀ {n : ℕ} {F : (Fin (n + 1) → SUN 2) → ℝ}, Continuous F →
      ∫ c, F c ∂hM (Fin (n + 1)) = ∫ a, ∫ c, F (Fin.cons a c) ∂hM (Fin n) ∂sunHaar 2 := fun hF =>
    RH.SpectralWeight.integral_cons (sunHaar 2) hF
  have k1 : ∀ a : SUN 2, Continuous fun c : Fin 3 → SUN 2 => quad u A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ (Fin.cons a c) := fun a =>
    cq.comp (RH.SpectralWeight.continuous_cons.comp (Continuous.prodMk_right a))
  have k2 : ∀ a b : SUN 2, Continuous fun c : Fin 2 → SUN 2 =>
      quad u A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ (Fin.cons a (Fin.cons b c : Fin 3 → SUN 2)) := fun a b =>
    (k1 a).comp (RH.SpectralWeight.continuous_cons.comp (Continuous.prodMk_right b))
  have k3 : ∀ a b e : SUN 2, Continuous fun c : Fin 1 → SUN 2 =>
      quad u A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ (Fin.cons a (Fin.cons b (Fin.cons e c : Fin 2 → SUN 2) : Fin 3 → SUN 2)) := fun a b e =>
    (k2 a b).comp (RH.SpectralWeight.continuous_cons.comp (Continuous.prodMk_right e))
  have e0 : ∫ c, quad u A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ c ∂hM (Fin 4) =
      ∫ a, ∫ b, ∫ e, ∫ d, (u.w (A₀ * a * b⁻¹ * D₀⁻¹) * u.w (A₁ * B₀ * e⁻¹ * a⁻¹) *
        (u.w (b * d * C₀⁻¹ * D₁⁻¹) * u.w (e * B₁ * C₁⁻¹ * d⁻¹))) ∂sunHaar 2 ∂sunHaar 2 ∂sunHaar 2 ∂sunHaar 2 := by
    rw [cons cq]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only []
    rw [cons (k1 a)]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    simp only []
    rw [cons (k2 a b)]
    refine integral_congr_ae (Eventually.of_forall fun e => ?_)
    simp only []
    rw [cons (k3 a b e)]
    refine integral_congr_ae (Eventually.of_forall fun d => ?_)
    have hv : ∀ c : Fin 0 → SUN 2, quad u A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁
        (Fin.cons a (Fin.cons b (Fin.cons e (Fin.cons d c : Fin 1 → SUN 2) : Fin 2 → SUN 2) : Fin 3 → SUN 2)) =
        u.w (A₀ * a * b⁻¹ * D₀⁻¹) * u.w (A₁ * B₀ * e⁻¹ * a⁻¹) *
          (u.w (b * d * C₀⁻¹ * D₁⁻¹) * u.w (e * B₁ * C₁⁻¹ * d⁻¹)) := fun c => rfl
    simp only [hv, integral_const, probReal_univ, one_smul]
  rw [e0]
  -- for fixed `a`, exchange so that `d` is outermost
  have key : ∀ a : SUN 2, ∫ b, ∫ e, ∫ d, (u.w (A₀ * a * b⁻¹ * D₀⁻¹) * u.w (A₁ * B₀ * e⁻¹ * a⁻¹) *
        (u.w (b * d * C₀⁻¹ * D₁⁻¹) * u.w (e * B₁ * C₁⁻¹ * d⁻¹))) ∂sunHaar 2 ∂sunHaar 2 ∂sunHaar 2 =
      (convW (convW u)).w (A₀ * A₁ * (B₀ * B₁) * (C₀ * C₁)⁻¹ * (D₀ * D₁)⁻¹) := fun a => by
    have s1 : ∀ b : SUN 2, ∫ e, ∫ d, (u.w (A₀ * a * b⁻¹ * D₀⁻¹) * u.w (A₁ * B₀ * e⁻¹ * a⁻¹) *
          (u.w (b * d * C₀⁻¹ * D₁⁻¹) * u.w (e * B₁ * C₁⁻¹ * d⁻¹))) ∂sunHaar 2 ∂sunHaar 2 =
        ∫ d, u.w (D₀⁻¹ * A₀ * a * b⁻¹) * u.w (b * (d * C₀⁻¹ * D₁⁻¹)) *
          (convW u).w (a⁻¹ * A₁ * B₀ * (B₁ * C₁⁻¹ * d⁻¹)) ∂sunHaar 2 := fun b => by
      have hc : Continuous fun p : SUN 2 × SUN 2 => u.w (A₀ * a * b⁻¹ * D₀⁻¹) * u.w (A₁ * B₀ * p.1⁻¹ * a⁻¹) *
          (u.w (b * p.2 * C₀⁻¹ * D₁⁻¹) * u.w (p.1 * B₁ * C₁⁻¹ * p.2⁻¹)) := by
        refine (continuous_const.mul (u.cont.comp ?_)).mul ((u.cont.comp ?_).mul (u.cont.comp ?_)) <;> fun_prop
      refine (swap2 hc).trans ?_
      refine integral_congr_ae (Eventually.of_forall fun d => ?_)
      have e1 : ∀ e : SUN 2, u.w (A₀ * a * b⁻¹ * D₀⁻¹) * u.w (A₁ * B₀ * e⁻¹ * a⁻¹) *
          (u.w (b * d * C₀⁻¹ * D₁⁻¹) * u.w (e * B₁ * C₁⁻¹ * d⁻¹)) =
          (u.w (D₀⁻¹ * A₀ * a * b⁻¹) * u.w (b * (d * C₀⁻¹ * D₁⁻¹))) *
            (u.w (a⁻¹ * A₁ * B₀ * e⁻¹) * u.w (e * (B₁ * C₁⁻¹ * d⁻¹))) := fun e => by
        have g1 : u.w (A₀ * a * b⁻¹ * D₀⁻¹) = u.w (D₀⁻¹ * A₀ * a * b⁻¹) := by
          rw [w_comm u (A₀ * a * b⁻¹) D₀⁻¹]; congr 1; group
        have g2 : u.w (A₁ * B₀ * e⁻¹ * a⁻¹) = u.w (a⁻¹ * A₁ * B₀ * e⁻¹) := by
          rw [w_comm u (A₁ * B₀ * e⁻¹) a⁻¹]; congr 1; group
        have g3 : b * d * C₀⁻¹ * D₁⁻¹ = b * (d * C₀⁻¹ * D₁⁻¹) := by group
        have g4 : e * B₁ * C₁⁻¹ * d⁻¹ = e * (B₁ * C₁⁻¹ * d⁻¹) := by group
        rw [g1, g2, g3, g4]; ring
      show ∫ e, u.w (A₀ * a * b⁻¹ * D₀⁻¹) * u.w (A₁ * B₀ * e⁻¹ * a⁻¹) *
          (u.w (b * d * C₀⁻¹ * D₁⁻¹) * u.w (e * B₁ * C₁⁻¹ * d⁻¹)) ∂sunHaar 2 = _
      simp only [e1]
      rw [integral_const_mul, conv_glue]
    simp only [s1]
    have hc : Continuous fun p : SUN 2 × SUN 2 => u.w (D₀⁻¹ * A₀ * a * p.1⁻¹) * u.w (p.1 * (p.2 * C₀⁻¹ * D₁⁻¹)) *
        (convW u).w (a⁻¹ * A₁ * B₀ * (B₁ * C₁⁻¹ * p.2⁻¹)) := by
      refine ((u.cont.comp ?_).mul (u.cont.comp ?_)).mul ((convW u).cont.comp ?_) <;> fun_prop
    refine (swap2 hc).trans ?_
    have s2 : ∀ d : SUN 2, ∫ b, u.w (D₀⁻¹ * A₀ * a * b⁻¹) * u.w (b * (d * C₀⁻¹ * D₁⁻¹)) *
          (convW u).w (a⁻¹ * A₁ * B₀ * (B₁ * C₁⁻¹ * d⁻¹)) ∂sunHaar 2 =
        (convW u).w (a⁻¹ * A₁ * B₀ * B₁ * C₁⁻¹ * d⁻¹) * (convW u).w (d * (C₀⁻¹ * D₁⁻¹ * D₀⁻¹ * A₀ * a)) := fun d => by
      rw [integral_mul_const, conv_glue, mul_comm]
      congr 1
      · congr 1; group
      · rw [w_comm (convW u) d, w_comm (convW u) (D₀⁻¹ * A₀ * a) (d * C₀⁻¹ * D₁⁻¹),
          ← (convW u).conj d (C₀⁻¹ * D₁⁻¹ * D₀⁻¹ * A₀ * a * d)]
        congr 1; group
    simp only [s2]
    rw [conv_glue, ← (convW (convW u)).conj (A₀ * a) (a⁻¹ * A₁ * B₀ * B₁ * C₁⁻¹ * (C₀⁻¹ * D₁⁻¹ * D₀⁻¹ * A₀ * a))]
    congr 1; group
  simp only [key, integral_const, probReal_univ, one_smul]

/-! ## The links of the doubled lattice -/

/-- The corner next to the origin in the direction `μ`. -/
def one1 (μ : Fin 4) : Fin 4 → Bool := fun ρ => decide (ρ = μ)

/-- The corner across a plane. -/
def two2 (p : Plane) : Fin 4 → Bool := fun ρ => decide (ρ = p.1.1 ∨ ρ = p.1.2)

/-- The four links inside a face: corner and direction. -/
def inner4 (p : Plane) : Fin 4 → (Fin 4 → Bool) × Fin 4 :=
  ![(one1 p.1.1, p.1.2), (one1 p.1.2, p.1.1), (two2 p, p.1.1), (two2 p, p.1.2)]

theorem inner4_inj : Function.Injective fun q : Plane × Fin 4 => inner4 q.1 q.2 := by
  intro q q' h
  revert q q'
  decide

theorem inner4_ne_zero (p : Plane) (j : Fin 4) (μ : Fin 4) : inner4 p j ≠ (fun _ => false, μ) := by
  revert p j μ; decide

theorem inner4_ne_one (p : Plane) (j : Fin 4) (μ : Fin 4) : inner4 p j ≠ (one1 μ, μ) := by
  revert p j μ; decide

theorem corner_sets (p : Plane) :
    (fun _ => false) ∉ ({one1 p.1.1, one1 p.1.2, two2 p} : Finset (Fin 4 → Bool)) ∧
    one1 p.1.1 ∉ ({one1 p.1.2, two2 p} : Finset (Fin 4 → Bool)) ∧ one1 p.1.2 ∉ ({two2 p} : Finset (Fin 4 → Bool)) := by
  revert p; decide

theorem corner_steps (p : Plane) :
    Function.update (fun _ => false) p.1.1 true = one1 p.1.1 ∧ Function.update (fun _ => false) p.1.2 true = one1 p.1.2 ∧
    (one1 p.1.1 p.1.1 = true ∧ Function.update (one1 p.1.1) p.1.1 false = fun _ => false) ∧
    (one1 p.1.1 p.1.2 = false ∧ Function.update (one1 p.1.1) p.1.2 true = two2 p) ∧
    (one1 p.1.2 p.1.1 = false ∧ Function.update (one1 p.1.2) p.1.1 true = two2 p) ∧
    (one1 p.1.2 p.1.2 = true ∧ Function.update (one1 p.1.2) p.1.2 false = fun _ => false) ∧
    (two2 p p.1.1 = true ∧ Function.update (two2 p) p.1.1 false = one1 p.1.2) ∧
    (two2 p p.1.2 = true ∧ Function.update (two2 p) p.1.2 false = one1 p.1.1) := by
  revert p; decide

section lattice

variable {Y : Type} [Fintype Y]

/-- The links inside the faces of `Y`. -/
def inL (k : (Y × Plane) × Fin 4) : Dbl Y × Fin 4 := ((k.1.1, (inner4 k.1.2 k.2).1), (inner4 k.1.2 k.2).2)

theorem inL_inj : Function.Injective (inL (Y := Y)) := by
  rintro ⟨⟨y, p⟩, j⟩ ⟨⟨y', p'⟩, j'⟩ h
  simp only [inL, Prod.mk.injEq] at h
  have h2 : inner4 p j = inner4 p' j' := Prod.ext h.1.2 h.2
  have h3 := @inner4_inj (p, j) (p', j') h2
  simp only [Prod.mk.injEq] at h3
  rw [h.1.1, h3.1, h3.2]

theorem prod_corners (p : Plane) (f : (Fin 4 → Bool) → ℝ) :
    ∏ ε : Fin 4 → Bool, f ε ^ moveC ε p =
      (f (fun _ => false) ^ 4 * f (one1 p.1.1) ^ 4) * (f (one1 p.1.2) ^ 4 * f (two2 p) ^ 4) := by
  have h : ∀ p : Plane, (Finset.univ.filter fun ε : Fin 4 → Bool => ∀ ρ, ρ ≠ p.1.1 → ρ ≠ p.1.2 → ε ρ = false) =
      {fun _ => false, one1 p.1.1, one1 p.1.2, two2 p} := by decide
  have h1 : ∀ ε, f ε ^ moveC ε p = if (∀ ρ, ρ ≠ p.1.1 → ρ ≠ p.1.2 → ε ρ = false) then f ε ^ 4 else 1 := fun ε => by
    unfold moveC; split_ifs <;> simp
  obtain ⟨n1, n2, n3⟩ := corner_sets p
  simp only [h1]
  rw [← Finset.prod_filter, h p, Finset.prod_insert n1, Finset.prod_insert n2, Finset.prod_insert n3, Finset.prod_singleton]
  ring

variable (s : Fin 4 → Equiv.Perm Y)

theorem step_corner (μ : Fin 4) (y : Y) (ε ε' : Fin 4 → Bool) (h0 : ε μ = false) (h : Function.update ε μ true = ε') :
    dstep s μ (y, ε) = (y, ε') := by
  simp [dstep, h0, h]

theorem step_corner' (μ : Fin 4) (y : Y) (ε ε' : Fin 4 → Bool) (h0 : ε μ = true) (h : Function.update ε μ false = ε') :
    dstep s μ (y, ε) = (s μ y, ε') := by
  simp [dstep, h0, h]

/-- The link of `Y` from its two halves. -/
def joinL (U : Dbl Y × Fin 4 → SUN 2) (l : Y × Fin 4) : SUN 2 := U ((l.1, fun _ => false), l.2) * U ((l.1, one1 l.2), l.2)

/-- The four small faces of the face `(y, p)`, as `quad`. -/
theorem quad_eq (ω : PlaqWeight 2) (U : Dbl Y × Fin 4 → SUN 2) (y : Y) (p : Plane) :
    ∏ ε : Fin 4 → Bool, ω.w (plaq4 (dstep s) (fun x μ => U (x, μ)) (y, ε) p.1.1 p.1.2) ^ moveC ε p =
      quad (powW ω) (U ((y, fun _ => false), p.1.1)) (U ((y, one1 p.1.1), p.1.1))
        (U ((s p.1.1 y, fun _ => false), p.1.2)) (U ((s p.1.1 y, one1 p.1.2), p.1.2))
        (U ((s p.1.2 y, fun _ => false), p.1.1)) (U ((s p.1.2 y, one1 p.1.1), p.1.1))
        (U ((y, fun _ => false), p.1.2)) (U ((y, one1 p.1.2), p.1.2)) (fun j => U (inL ((y, p), j))) := by
  rw [prod_corners p fun ε => ω.w (plaq4 (dstep s) (fun x μ => U (x, μ)) (y, ε) p.1.1 p.1.2)]
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := corner_steps p
  have a1 : dstep s p.1.1 (y, fun _ => false) = (y, one1 p.1.1) := step_corner s _ _ _ _ rfl b1
  have a2 : dstep s p.1.2 (y, fun _ => false) = (y, one1 p.1.2) := step_corner s _ _ _ _ rfl b2
  have a3 : dstep s p.1.1 (y, one1 p.1.1) = (s p.1.1 y, fun _ => false) := step_corner' s _ _ _ _ b3.1 b3.2
  have a4 : dstep s p.1.2 (y, one1 p.1.1) = (y, two2 p) := step_corner s _ _ _ _ b4.1 b4.2
  have a5 : dstep s p.1.1 (y, one1 p.1.2) = (y, two2 p) := step_corner s _ _ _ _ b5.1 b5.2
  have a6 : dstep s p.1.2 (y, one1 p.1.2) = (s p.1.2 y, fun _ => false) := step_corner' s _ _ _ _ b6.1 b6.2
  have a7 : dstep s p.1.1 (y, two2 p) = (s p.1.1 y, one1 p.1.2) := step_corner' s _ _ _ _ b7.1 b7.2
  have a8 : dstep s p.1.2 (y, two2 p) = (s p.1.2 y, one1 p.1.1) := step_corner' s _ _ _ _ b8.1 b8.2
  simp only [plaq4, a1, a2, a3, a4, a5, a6, a7, a8]
  rfl

/-- The links joined in pairs have product Haar measure. -/
theorem integral_joinL {G : (Y × Fin 4 → SUN 2) → ℝ} (hG : Continuous G) :
    ∫ U, G (joinL U) ∂hM (Dbl Y × Fin 4) = ∫ V, G V ∂hM (Y × Fin 4) := by
  have hι : Function.Injective fun l : Y × Fin 4 => (((l.1, fun _ => false), l.2) : Dbl Y × Fin 4) := by
    rintro ⟨y, μ⟩ ⟨y', μ'⟩ h
    simp only [Prod.mk.injEq] at h
    rw [h.1.1, h.2]
  have hc : Continuous fun U : Dbl Y × Fin 4 → SUN 2 => G (joinL U) := hG.comp (by unfold joinL; fun_prop)
  rw [integral_ovr hι hc]
  have h1 : ∀ U : Dbl Y × Fin 4 → SUN 2, ∫ c, G (joinL (ovr (fun l : Y × Fin 4 => ((l.1, fun _ => false), l.2)) U c)) ∂hM (Y × Fin 4) =
      ∫ V, G V ∂hM (Y × Fin 4) := fun U => by
    have e : ∀ c : Y × Fin 4 → SUN 2, joinL (ovr (fun l : Y × Fin 4 => (((l.1, fun _ => false), l.2) : Dbl Y × Fin 4)) U c) =
        fun l : Y × Fin 4 => c l * U ((l.1, one1 l.2), l.2) := fun c => by
      funext l
      unfold joinL
      rw [ovr_in hι U c l, ovr_out U c]
      intro k h
      simp only [Prod.mk.injEq] at h
      have := congrFun h.1.2 l.2
      simp [one1] at this
    simp only [e]
    have m : MeasurePreserving (fun c : Y × Fin 4 → SUN 2 => fun l : Y × Fin 4 => c l * U ((l.1, one1 l.2), l.2)) (hM (Y × Fin 4)) (hM (Y × Fin 4)) :=
      measurePreserving_pi (fun _ => sunHaar 2) (fun _ => sunHaar 2) (f := fun (l : Y × Fin 4) (c : SUN 2) => c * U ((l.1, one1 l.2), l.2)) fun l =>
        measurePreserving_mul_right (sunHaar 2) _
    have h2 := integral_map (μ := hM (Y × Fin 4)) m.measurable.aemeasurable hG.aestronglyMeasurable
    rw [m.map_eq] at h2
    exact h2.symm
  simp only [h1, integral_const, probReal_univ, one_smul]

theorem partW_flat {X : Type} [Fintype X] (ω : PlaqWeight 2) (sh : Fin 4 → X → X) (θ : X → Plane → ℕ) :
    partW ω sh θ = ∫ U, prodW ω sh θ (fun x μ => U (x, μ)) ∂hM (X × Fin 4) :=
  ((RH.TransferOperator.measurePreserving_curry (ι := X) (κ := Fin 4) (sunHaar 2)).integral_comp'
    (f := MeasurableEquiv.curry X (Fin 4) (SUN 2)) (prodW ω sh θ)).symm

/-- **The decimation**: the bond-moved doubled lattice is the lattice `Y` with the weight `mkStep ω`, exactly. -/
theorem decimation (ω : PlaqWeight 2) : partW ω (dstep s) move = partW (mkStep ω) (fun μ => s μ) (fun _ _ => 1) := by
  rw [partW_flat, partW_flat]
  have c1 : Continuous fun U : Dbl Y × Fin 4 → SUN 2 => prodW ω (dstep s) move fun x μ => U (x, μ) :=
    (continuous_prodW ω _ _).comp (by fun_prop)
  have c2 : Continuous fun V : Y × Fin 4 → SUN 2 => prodW (mkStep ω) (fun μ => s μ) (fun _ _ => 1) fun x μ => V (x, μ) :=
    (continuous_prodW (mkStep ω) _ _).comp (by fun_prop)
  rw [integral_ovr inL_inj c1, ← integral_joinL c2]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only []
  have o0 : ∀ (c : (Y × Plane) × Fin 4 → SUN 2) (y : Y) (μ : Fin 4),
      ovr inL U c ((y, fun _ => false), μ) = U ((y, fun _ => false), μ) := fun c y μ =>
    ovr_out U c fun k h => inner4_ne_zero k.1.2 k.2 μ (Prod.ext (congrArg (fun l => l.1.2) h) (congrArg (fun l => l.2) h))
  have o1 : ∀ (c : (Y × Plane) × Fin 4 → SUN 2) (y : Y) (μ : Fin 4),
      ovr inL U c ((y, one1 μ), μ) = U ((y, one1 μ), μ) := fun c y μ =>
    ovr_out U c fun k h => inner4_ne_one k.1.2 k.2 μ (Prod.ext (congrArg (fun l => l.1.2) h) (congrArg (fun l => l.2) h))
  -- the product over the faces of `Y`
  have e1 : ∀ c : (Y × Plane) × Fin 4 → SUN 2, prodW ω (dstep s) move (fun x μ => ovr inL U c (x, μ)) =
      ∏ q : Y × Plane, quad (powW ω) (U ((q.1, fun _ => false), q.2.1.1)) (U ((q.1, one1 q.2.1.1), q.2.1.1))
        (U ((s q.2.1.1 q.1, fun _ => false), q.2.1.2)) (U ((s q.2.1.1 q.1, one1 q.2.1.2), q.2.1.2))
        (U ((s q.2.1.2 q.1, fun _ => false), q.2.1.1)) (U ((s q.2.1.2 q.1, one1 q.2.1.1), q.2.1.1))
        (U ((q.1, fun _ => false), q.2.1.2)) (U ((q.1, one1 q.2.1.2), q.2.1.2)) (fun j => c (q, j)) := fun c => by
    unfold prodW
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun p _ => ?_
    refine (quad_eq s ω (ovr inL U c) y p).trans ?_
    simp only [o0, o1, ovr_in inL_inj]
  simp only [e1]
  have m := RH.TransferOperator.measurePreserving_curry (ι := Y × Plane) (κ := Fin 4) (sunHaar 2)
  have e2 := m.integral_comp' (f := MeasurableEquiv.curry (Y × Plane) (Fin 4) (SUN 2))
    (fun c : Y × Plane → Fin 4 → SUN 2 => ∏ q : Y × Plane,
      quad (powW ω) (U ((q.1, fun _ => false), q.2.1.1)) (U ((q.1, one1 q.2.1.1), q.2.1.1))
        (U ((s q.2.1.1 q.1, fun _ => false), q.2.1.2)) (U ((s q.2.1.1 q.1, one1 q.2.1.2), q.2.1.2))
        (U ((s q.2.1.2 q.1, fun _ => false), q.2.1.1)) (U ((s q.2.1.2 q.1, one1 q.2.1.1), q.2.1.1))
        (U ((q.1, fun _ => false), q.2.1.2)) (U ((q.1, one1 q.2.1.2), q.2.1.2)) (c q))
  refine Eq.trans e2 ?_
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun (q : Y × Plane) (c : Fin 4 → SUN 2) =>
      quad (powW ω) (U ((q.1, fun _ => false), q.2.1.1)) (U ((q.1, one1 q.2.1.1), q.2.1.1))
        (U ((s q.2.1.1 q.1, fun _ => false), q.2.1.2)) (U ((s q.2.1.1 q.1, one1 q.2.1.2), q.2.1.2))
        (U ((s q.2.1.2 q.1, fun _ => false), q.2.1.1)) (U ((s q.2.1.2 q.1, one1 q.2.1.1), q.2.1.1))
        (U ((q.1, fun _ => false), q.2.1.2)) (U ((q.1, one1 q.2.1.2), q.2.1.2)) c)]
  unfold prodW
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun y _ => Finset.prod_congr rfl fun p _ => ?_
  rw [face_integral, pow_one]
  rfl

/-- **The fine lattice against the blocked one**: with the weight `ω` on the doubled lattice and the weight `mkStep ω` on `Y`, the partition
function of the fine lattice is at most that of the coarse one. -/
theorem partW_le_mkStep (ω : PlaqWeight 2) (hs : ∀ μ ν y, s μ (s ν y) = s ν (s μ y)) :
    partW ω (dstep s) (fun _ _ => 1) ≤ partW (mkStep ω) (fun μ => s μ) (fun _ _ => 1) :=
  (bondMove_le s ω hs).trans (decimation s ω).le

end lattice

end RH.WeakCoupling

#print axioms RH.WeakCoupling.ovr_mp
#print axioms RH.WeakCoupling.face_integral
#print axioms RH.WeakCoupling.decimation
#print axioms RH.WeakCoupling.partW_le_mkStep
