import Vendor.Whole.Jan01.FromSymmetry.FluxEmpty
import Vendor.Whole.Jan01.SphereField.Observer
import Vendor.Whole.Jan01.OneConstant.Universes

/-!
# One number through gravity, heat and a field

**In plain words.** A law of gravity that is a form and turns with the frame, in four dimensions, has one number `Λ` in it. This file follows that one number. It is the curvature of the law's empty space. It is the heat an observer sees there, `Λ = 12π²T²`. And it says which closed universes an `SU(2)` field can hold up, when the law reads the stress of the field. The last two meet: a field at rest holds up a universe at rest exactly if its charge is `e² = 64π³ G T²`, with `T` the heat of the same law's empty space.

* `table`, `Obeys`: what the law says in a frame, as a table; the law reads the source `T` with the strength `ν`.
* `Number`: `N` is the law's strength and `Λ` its number: the law with a source is Einstein's equation with that `Λ`.
* **`exists_number`**: every such law has them (and every number has a law: `Every.lean`). **`number_unique`**: one pair only. `obeys_empty`: with no source the law itself is zero, in every frame.
* `Holds`: a closed universe and an `SU(2)` field: the equations of Yang and Mills on the metric, and the law with the field's stress as its source.
* **`rest_is_heat`**: an observer in the law's empty space sees heat at `T`. Then a field at rest holds up a universe at rest exactly if `e² = 64π³ G T²`.
* **`one_thread`**: all of it for one law.

**What it teaches.** Empty space, its heat and the matter that stands still in it are not three choices. The matter acts on the geometry here, through the law itself: geometry and field cannot be chosen apart.

**What it is not.** The field is classical. `G`, `e` and that the source is the stress with the strength `8πG` are put in; `Action.lean` takes the source and its strength from the one action of `OneAction`. The observer's sphere has the radius `1/H` of the law's empty space, `Λ = 3H²`; that this sphere is the imaginary time of that space is classical and not proved here. The universe at rest is not the empty one; it has the same law. It is not stable, and that is not proved here.

Used by name: `natural_einstein`, `star_zero_iff`, `ricG_pull`, `ricG_curv`, `hasSigns_lz`, `conj_cancel` (`FromSymmetry`); `observer_warm` (`SphereField`); `field_iff` (`OneConstant`); `static_iff`, `isGaugeUniverse_iff` (`GaugeUniverse`); `exists_universe`, `deSitter_closed_isEinstein` (`Friedmann`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneThread

open Set Matrix RH.CascadeBoxes RH.GravityLaw RH.GravityLaw.Covariance RH.GravityLaw.Identities RH.GravityLaw.Friedmann RH.FromSymmetry RH.GaugeUniverse

open scoped Real
attribute [-instance] Classical.decEq Classical.propDecidable

variable {i₀ : Fin 4} {Φ : Flux} {g T : MetricField 4} {V : Set (Coord 4)} {N Λ : ℝ}

/-! ## The law with a source -/

/-- What the law says of the curvature of `g` at `p` in the frame `P`, as a table. -/
def table (i₀ : Fin 4) (Φ : Flux) (g : MetricField 4) (p : Coord 4) (P : Mat 4) : Mat 4 := star (lz i₀) Φ (pullT P fun a b c d => riemannLow g a b c d p)

/-- **The law reads the source `T` with the strength `ν`**: at every point and in every frame its table is `ν` times that of `T`. -/
def Obeys (i₀ : Fin 4) (Φ : Flux) (ν : ℝ) (g T : MetricField 4) (V : Set (Coord 4)) : Prop :=
  ∀ p ∈ V, ∀ P : Mat 4, IsUnit P.det → Pᵀ * g p * P = diagonal (lz i₀) → table i₀ Φ g p P = ν • (Pᵀ * T p * P)

/-- **`N` is the strength of the law and `Λ` its number**: with any source the law is Einstein's equation with `Λ`. -/
structure Number (i₀ : Fin 4) (Φ : Flux) (N Λ : ℝ) : Prop where
  ne : N ≠ 0
  reads : ∀ (g T : MetricField 4) (V : Set (Coord 4)) (κ : ℝ), IsOpen V → IsMetricOn g V → (∀ p ∈ V, IsLorentzianAt g p) → (Obeys i₀ Φ (N * κ) g T V ↔ EinsteinEquation g Λ κ T V)

/-- A law whose table is `α (Ric − ½ R) + l` has the strength `α` and the number `l/α`. -/
theorem number_of_table {α l : ℝ} (hα : α ≠ 0) (h : ∀ R : Alg 4, star (lz i₀) Φ R.1 = α • ric (lz i₀) R.1 + (-(α / 2) * scal (lz i₀) R.1 + l) • diagonal (lz i₀)) : Number i₀ Φ α (l / α) := by
  have hε := lz_sq i₀
  refine ⟨hα, fun g T V κ hV hg hL => forall₂_congr fun p hp => ?_⟩
  have tab : ∀ P : Mat 4, IsUnit P.det → Pᵀ * g p * P = diagonal (lz i₀) → table i₀ Φ g p P = α • (Pᵀ * (ricM g p + (-(1 / 2) * scalarCurvature g p + l / α) • g p) * P) := fun P hP e => by
    have h1 := h (pull P (curv hV hg hp))
    rw [show table i₀ Φ g p P = star (lz i₀) Φ (pull P (curv hV hg hp)).1 from rfl, h1]
    show α • ric (lz i₀) (pullT P (curv hV hg hp).1) + (-(α / 2) * scal (lz i₀) (pullT P (curv hV hg hp).1) + l) • diagonal (lz i₀) = _
    rw [← ricG_diag hε, ← scG_diag hε, ← e, ricG_pull hP, scG_pull hP, ricG_curv, scG_curv]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
    congr 2
    field_simp
  have mat : (∀ k j, einsteinTensor g k j p + l / α * g p k j = κ * T p k j) ↔ ricM g p + (-(1 / 2) * scalarCurvature g p + l / α) • g p = κ • T p := by
    rw [← Matrix.ext_iff]
    refine forall₂_congr fun k j => ?_
    show ricci g k j p - 1 / 2 * scalarCurvature g p * g p k j + l / α * g p k j = κ * T p k j ↔ ricci g k j p + (-(1 / 2) * scalarCurvature g p + l / α) * g p k j = κ * T p k j
    constructor <;> intro e <;> linarith
  rw [mat]
  constructor
  · intro h0
    obtain ⟨P, hP, e⟩ := hasSigns_lz (hL p hp) i₀
    refine conj_cancel hP ?_
    have h1 := h0 P hP e
    rw [tab P hP e, mul_smul] at h1
    rw [smul_right_injective _ hα h1, Matrix.mul_smul, Matrix.smul_mul]
  · intro h0 P hP e
    rw [tab P hP e, h0, Matrix.mul_smul, Matrix.smul_mul, smul_smul]

/-- **Every law that is a form, turns with the frame and reads the curvature has a strength and a number.** -/
theorem exists_number (i₀ : Fin 4) {Φ : Flux} (hF : IsForm Φ) (hQ : ∀ M ∈ Lorentz i₀, TurnsForm Φ M)
    (reads : ∃ a r, ∃ R : Alg 4, Φ a (fun i => ax (r i)) (cu (lz i₀) R.1 r) ≠ Φ a (fun i => ax (r i)) 0) : ∃ N Λ : ℝ, Number i₀ Φ N Λ := by
  obtain ⟨α, l, h⟩ := natural_einstein i₀ hF hQ
  have hα : α ≠ 0 := fun h0 => by
    obtain ⟨a, r, R, hR⟩ := reads
    refine hR (blind (lz_sq i₀) hF R ?_ a r)
    have z := h 0
    rw [h R, h0] at *
    rw [show ((0 : Alg 4) : Cu 4) = 0 from rfl] at z
    rw [z]; simp
  exact ⟨α, l / α, number_of_table hα h⟩

/-- **With no source the law itself is zero**, for every direction and every three axes of every frame. -/
theorem obeys_empty (hF : IsForm Φ) (hV : IsOpen V) (hg : IsMetricOn g V) (ν : ℝ) : Obeys i₀ Φ ν g 0 V ↔
    ∀ p ∈ V, ∀ P : Mat 4, IsUnit P.det → Pᵀ * g p * P = diagonal (lz i₀) → ∀ a (r : Fin 3 → Fin 4), Φ a (fun i => ax (r i)) (cu (lz i₀) (pullT P fun a b c d => riemannLow g a b c d p) r) = 0 := by
  refine forall₂_congr fun p hp => forall₃_congr fun P _ _ => ?_
  rw [show ν • (Pᵀ * (0 : MetricField 4) p * P) = 0 by simp]
  exact star_zero_iff (lz_sq i₀) hF (pull P (curv hV hg hp)).2

/-! ## The universes as metrics -/

theorem flrw_isMetricOn {a : ℝ → ℝ} {I : Set ℝ} (h : IsScale a I) (K : ℝ) : IsMetricOn (flrw a K) (slab I K) where
  smooth := fun p hp i j => by
    have ha : ContDiffAt ℝ 2 (fun q : Coord 4 => a (q 0)) p := (h.at hp.1).comp p (contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt
    have hc : ContDiffAt ℝ 2 (chart K) p := (contDiff_chart K).contDiffAt
    by_cases e : i = j
    · subst e
      by_cases e0 : i = 0
      · simpa [flrw, e0] using (ha.pow 2).neg
      · have q : ContDiffAt ℝ 2 (fun q : Coord 4 => a (q 0) ^ 2 / chart K q ^ 2) p := (ha.pow 2).div (hc.pow 2) (pow_ne_zero 2 hp.2)
        simpa [flrw, e0] using q
    · simpa [flrw, diagonal_apply_ne _ e] using contDiffAt_const
  symm := fun p _ => isSymm_diagonal _
  nondeg := fun p hp => by
    have ha := h.ne_zero _ hp.1
    have hc := hp.2
    rw [flrw, det_diagonal]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    split_ifs
    · exact neg_ne_zero.2 (pow_ne_zero 2 ha)
    · exact div_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hc)

theorem slab_open {I : Set ℝ} (hI : IsOpen I) (K : ℝ) : IsOpen (slab I K) :=
  (hI.preimage (continuous_apply (0 : Fin 4))).inter (isOpen_ne.preimage (contDiff_chart K (m := 0)).continuous)

/-- On a universe the law with a source is Einstein's equation. -/
theorem Number.universe (h : Number i₀ Φ N Λ) {a : ℝ → ℝ} {I : Set ℝ} (ha : IsScale a I) (K κ : ℝ) (T : MetricField 4) :
    Obeys i₀ Φ (N * κ) (flrw a K) T (slab I K) ↔ EinsteinEquation (flrw a K) Λ κ T (slab I K) :=
  h.reads _ _ _ κ (slab_open ha.isOpen K) (flrw_isMetricOn ha K) fun _ hp => flrw_isLorentzianAt (ha.ne_zero _ hp.1) hp.2

/-- For every number there is an empty universe. -/
theorem exists_empty (Λ : ℝ) : ∃ K, ∃ a : ℝ → ℝ, ∃ ε > 0, IsScale a (Ioo (-ε) ε) ∧ a 0 = 1 ∧ ∀ t ∈ Ioo (-ε) ε, Constraint Λ K 0 a t ∧ SecondOrder Λ K a t := by
  obtain ⟨a, ε, hε, hu, h0, -⟩ := exists_universe (Λ := Λ) (K := (Λ - 3) / 3) (G := 0) (ρ₀ := 0) (x := 1) (y := 1) one_ne_zero (by ring)
  obtain ⟨hs, h⟩ := isUniverse_iff.1 hu
  exact ⟨_, a, ε, hε, hs, h0, fun t ht => by simpa using h t ht⟩

/-- Empty space for the number `Λ` has the metric itself for a source, if the law's number is `Λ + 1`. -/
theorem self_source {a : ℝ → ℝ} {I : Set ℝ} {K Λ : ℝ} (ha : IsScale a I) (h : ∀ t ∈ I, Constraint Λ K 0 a t ∧ SecondOrder Λ K a t) (M c : ℝ) (hc : M = Λ + c) :
    EinsteinEquation (flrw a K) M c (flrw a K) (slab I K) := fun p hp k j => by
  have e := (einstein_iff ha K Λ 0 0).2 (fun t ht => by simpa using h t ht) p hp k j
  rw [zero_mul] at e
  rw [hc]; linarith

/-- **The law has one strength and one number.** -/
theorem number_unique {N' Λ' : ℝ} (h : Number i₀ Φ N Λ) (h' : Number i₀ Φ N' Λ') : N = N' ∧ Λ = Λ' := by
  have hL : Λ = Λ' := by
    obtain ⟨K, a, ε, hε, hs, h0, hE⟩ := exists_empty Λ
    have m : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
    have e1 := (h.universe hs K 0 0).2 fun p hp k j => by simpa using (einstein_iff hs K Λ 0 0).2 (fun t ht => by simpa using hE t ht) p hp k j
    have e2 : EinsteinEquation (flrw a K) Λ' 0 0 (slab (Ioo (-ε) ε) K) := (h'.universe hs K 0 0).1 (by simpa using e1)
    have e3 := ((einstein_iff hs K Λ' 0 0).1 (fun p hp k j => by simpa using e2 p hp k j) 0 m).2
    have e4 := (hE 0 m).2
    rw [SecondOrder, h0] at e3 e4
    linarith
  refine ⟨?_, hL⟩
  subst hL
  obtain ⟨K, a, ε, hε, hs, h0, hE⟩ := exists_empty (Λ - 1)
  have m : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have src := self_source hs hE Λ 1 (by ring)
  have o1 := (h.universe hs K 1 _).2 src
  have o2 := (h'.universe hs K 1 _).2 src
  have hp := slab_origin m K
  obtain ⟨P, hP, e⟩ := hasSigns_lz (flrw_isLorentzianAt (K := K) (hs.ne_zero _ hp.1) hp.2) i₀
  have q := (o1 _ hp P hP e).symm.trans (o2 _ hp P hP e)
  rw [e, mul_one, mul_one] at q
  have := congrFun (congrFun q i₀) i₀
  simp only [Matrix.smul_apply, diagonal_apply_eq, lz, if_true, smul_eq_mul] at this
  linarith

/-! ## The heat of the law's empty space -/

/-- The rate `H` of the empty space of the number `Λ = 3H²`. -/
def rate (Λ : ℝ) : ℝ := √(Λ / 3)

theorem rate_pos (h : 0 < Λ) : 0 < rate Λ := Real.sqrt_pos.2 (by positivity)

theorem rate_sq (h : 0 < Λ) : 3 * rate Λ ^ 2 = Λ := by rw [rate, Real.sq_sqrt (by positivity)]; ring

/-- **The closed empty universe of the law**, `1/(H cos η)`. -/
theorem Number.empty_space (h : Number i₀ Φ N Λ) (hL : 0 < Λ) (ν : ℝ) :
    Obeys i₀ Φ ν (flrw (fun t => 1 / (rate Λ * Real.cos t)) 1) 0 (slab (Ioo (-(π / 2)) (π / 2)) 1) := by
  have hH := (rate_pos hL).ne'
  have hs : IsScale (fun t => 1 / (rate Λ * Real.cos t)) (Ioo (-(π / 2)) (π / 2)) := by
    have hne : ∀ t ∈ Ioo (-(π / 2)) (π / 2), rate Λ * Real.cos t ≠ 0 := fun t ht => mul_ne_zero hH (Real.cos_pos_of_mem_Ioo ht).ne'
    exact ⟨isOpen_Ioo, contDiffOn_const.div (by fun_prop) hne, fun t ht => div_ne_zero one_ne_zero (hne t ht)⟩
  have e := deSitter_closed_isEinstein hH
  rw [rate_sq hL] at e
  have o := (h.universe hs 1 0 0).2 fun p hp k j => by
    have := (einstein_iff hs 1 Λ 0 0).2 (fun t ht => by simpa using (isEinstein_iff hs 1 Λ).1 e t ht) p hp k j
    simpa using this
  intro p hp P hP eP
  simpa using o p hp P hP eP

/-- **The observer in the law's empty space is warm at `T` exactly if `Λ = 12π²T²`**, for a free field of every mass and dimension. -/
theorem heat_iff {d : ℕ} (hd : 1 ≤ d) (s : ℝ) [Fact (0 < s)] (hL : 0 < Λ) {W : ℝ → ℂ} (hW : SphereField.Sees (SphereField.lapse d hd s (rate Λ)) (π / rate Λ) W) {T : ℝ} (hT : 0 < T) :
    SphereField.Heat (1 / T) W ↔ Λ = 12 * π ^ 2 * T ^ 2 := by
  have hH := rate_pos hL
  have hp := Real.pi_pos
  rw [SphereField.observer_warm hd s hH hW (by positivity), div_eq_div_iff hT.ne' hH.ne', one_mul]
  constructor
  · intro h; rw [← rate_sq hL, h]; ring
  · intro h
    have h2 : rate Λ ^ 2 = (2 * π * T) ^ 2 := by have := rate_sq hL; nlinarith
    exact (pow_left_inj₀ hH.le (by positivity) two_ne_zero).1 h2

/-! ## The field that holds up a universe of the law -/

/-- **A closed universe of the law, held up by an `SU(2)` field**: the equations of Yang and Mills on the metric, and the law with the stress of the field as its source. -/
structure Holds (i₀ : Fin 4) (Φ : Flux) (ν e : ℝ) (a φ : ℝ → ℝ) (I : Set ℝ) : Prop where
  scale : IsScale a I
  field : ContDiffOn ℝ 2 φ I
  yangMills : IsYangMillsOn (flrw a 1) (breathing φ) (slab I 1)
  law : Obeys i₀ Φ ν (flrw a 1) (gaugeStress e (flrw a 1) (breathing φ)) (slab I 1)

theorem Number.holds_iff (h : Number i₀ Φ N Λ) {κ e : ℝ} {a φ : ℝ → ℝ} {I : Set ℝ} : Holds i₀ Φ (N * κ) e a φ I ↔ IsGaugeUniverse Λ κ e a φ I :=
  ⟨fun u => ⟨u.scale, u.field, u.yangMills, (h.universe u.scale 1 κ _).1 u.law⟩, fun u => ⟨u.scale, u.field, u.yangMills, (h.universe u.scale 1 κ _).2 u.einstein⟩⟩

/-- **Matter at rest and the heat of empty space.** An observer in the empty space of the law sees heat at `T`. Then an `SU(2)` field at rest holds up a universe at rest, by the same law, exactly if its charge is `e² = 64π³ G T²`. -/
theorem rest_is_heat (h : Number i₀ Φ N Λ) (hL : 0 < Λ) {d : ℕ} (hd : 1 ≤ d) (s : ℝ) [Fact (0 < s)] {W : ℝ → ℂ} (hW : SphereField.Sees (SphereField.lapse d hd s (rate Λ)) (π / rate Λ) W) {T : ℝ} (hT : 0 < T)
    (warm : SphereField.Heat (1 / T) W) {G e : ℝ} (he : e ≠ 0) :
    (∃ c : ℝ, c ≠ 0 ∧ Holds i₀ Φ (N * (8 * π * G)) e (fun _ => c) (fun _ => 0) univ) ↔ e ^ 2 = 64 * π ^ 3 * G * T ^ 2 := by
  have t := (heat_iff hd s hL hW hT).1 warm
  simp only [h.holds_iff]
  rw [static_iff he]
  constructor
  · rintro ⟨-, h2⟩; rw [t] at h2; linarith
  · intro h2; exact ⟨hL, by rw [t, h2]; ring⟩

/-- **One number through gravity, heat and a field.** Take a law of gravity in four dimensions that is a form, turns with the frame under special relativity and reads the curvature. It has one strength `N` and one number `Λ`, and: (1) with any source it is Einstein's equation with `Λ`; (2) if `Λ > 0` its closed empty universe is `1/(H cos η)`, `Λ = 3H²`; (3) an observer there is warm at `T` exactly if `Λ = 12π²T²`;
(4) near any moment an `SU(2)` field holds up a closed universe by this law exactly if the curvature is `4Λ` there and `Λ a⁴ ≤ 3(a′² + a²)`; (5) at rest it does for some universe exactly if `Λ = 12π²T²` and `e² = 64π³ G T²` for some `T > 0`. -/
theorem one_thread (i₀ : Fin 4) {Φ : Flux} (hF : IsForm Φ) (hQ : ∀ M ∈ Lorentz i₀, TurnsForm Φ M)
    (reads : ∃ a r, ∃ R : Alg 4, Φ a (fun i => ax (r i)) (cu (lz i₀) R.1 r) ≠ Φ a (fun i => ax (r i)) 0) :
    ∃ N Λ : ℝ, Number i₀ Φ N Λ ∧ (∀ N' Λ', Number i₀ Φ N' Λ' → N' = N ∧ Λ' = Λ) ∧
      (0 < Λ → Obeys i₀ Φ N (flrw (fun t => 1 / (rate Λ * Real.cos t)) 1) 0 (slab (Ioo (-(π / 2)) (π / 2)) 1)) ∧
      (0 < Λ → ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) [Fact (0 < s)], ∃! W, SphereField.Sees (SphereField.lapse d hd s (rate Λ)) (π / rate Λ) W ∧ ∀ T, 0 < T → (SphereField.Heat (1 / T) W ↔ Λ = 12 * π ^ 2 * T ^ 2)) ∧
      (∀ (G e : ℝ), 0 < G → e ≠ 0 → ∀ (a : ℝ → ℝ) (I : Set ℝ), IsScale a I → ∀ t₀ ∈ I, ((∃ φ : ℝ → ℝ, ∃ ε > 0, Holds i₀ Φ (N * (8 * π * G)) e a φ (Ioo (t₀ - ε) (t₀ + ε))) ↔
        (∃ ε > 0, ∀ p ∈ slab (Ioo (t₀ - ε) (t₀ + ε)) 1, scalarCurvature (flrw a 1) p = 4 * Λ) ∧ Λ * a t₀ ^ 4 ≤ 3 * (deriv a t₀ ^ 2 + a t₀ ^ 2))) ∧
      ∀ (G e : ℝ), e ≠ 0 → ((∃ c : ℝ, c ≠ 0 ∧ Holds i₀ Φ (N * (8 * π * G)) e (fun _ => c) (fun _ => 0) univ) ↔ ∃ T : ℝ, 0 < T ∧ Λ = 12 * π ^ 2 * T ^ 2 ∧ e ^ 2 = 64 * π ^ 3 * G * T ^ 2) := by
  obtain ⟨N, Λ, h⟩ := exists_number i₀ hF hQ reads
  have hp := Real.pi_pos
  refine ⟨N, Λ, h, fun _ _ h' => number_unique h' h, fun hL => h.empty_space hL N, fun hL d hd s _ => ?_, fun G e hG he a I ha t₀ ht => ?_, fun G e he => ?_⟩
  · obtain ⟨W, hW, one⟩ := SphereField.observer_sees hd s (rate_pos hL)
    exact ⟨W, ⟨hW, fun T hT => heat_iff hd s hL hW hT⟩, fun W' h' => one W' h'.1⟩
  · simp only [h.holds_iff]
    exact OneConstant.field_iff ha hG he ht
  · simp only [h.holds_iff]
    rw [static_iff he]
    constructor
    · rintro ⟨hL, h2⟩
      have e1 : Λ = 12 * π ^ 2 * (rate Λ / (2 * π)) ^ 2 := by
        have := rate_sq hL
        field_simp; linarith
      refine ⟨rate Λ / (2 * π), div_pos (rate_pos hL) (by positivity), e1, ?_⟩
      generalize rate Λ / (2 * π) = T at e1
      rw [e1] at h2; linarith
    · rintro ⟨T, hT, h1, h2⟩
      exact ⟨by rw [h1]; positivity, by rw [h1, h2]; ring⟩

end RH.OneThread
