import Vendor.Whole.Dec24.GravityLaw.Friedmann.Curvature
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Einstein's equations of the metric with radiation are the Friedmann equation

The radiation fluid `T = (ρ + P) u u + P g`, `P = ρ/3`, `ρ = ρ₀/a⁴`, with `u` the unit normal of the slices of constant
conformal time. With cosmological constant `Λ` and coupling `κ`, Einstein's equations for `flrw a K` hold exactly when
`a'² = (Λ a⁴ − 3 K a² + κ ρ₀)/3` and `a'' = (2 Λ a³ − 3 K a)/3`. The second equation is the derivative of the first wherever
`a' ≠ 0`, hence on the closure of that set, and the first is conserved by the second.

On the proof path: `a'² = turning Λ K (κ ρ₀) (a²)/3` is read off from here, and the three maps of Boyle and Turok
(`a ↦ −a`, `η ↦ −η`, `a ↦ 1/a`) are maps of solutions of these equations.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Friedmann

open scoped BigOperators Topology Matrix
open Filter Set RH.GravityLaw.Calculus

/-! ## The radiation fluid -/

/-- The stress tensor `(ρ + P) u_k u_j + P g_kj` of a perfect fluid with covector `u`. -/
def perfectFluid (g : MetricField 4) (ρ P : Coord 4 → ℝ) (u : Coord 4 → Coord 4) :
    Coord 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  fun p => Matrix.of fun k j => (ρ p + P p) * (u p k * u p j) + P p * g p k j

/-- The covector `−|a| dη`. -/
def normal (a : ℝ → ℝ) (p : Coord 4) : Coord 4 := fun i => if i = 0 then -|a (p 0)| else 0

/-- `−|a| dη` is the unit normal of the slices: `g^{ij} u_i u_j = −1`, and it vanishes on every vector tangent to a slice. -/
theorem normal_unit {a : ℝ → ℝ} {K : ℝ} {p : Coord 4} (ha : a (p 0) ≠ 0) (hw : chart K p ≠ 0) :
    (∑ i, ∑ j, inverseMetric (flrw a K) p i j * normal a p i * normal a p j = -1) ∧
      ∀ v : Coord 4, v 0 = 0 → ∑ i, normal a p i * v i = 0 := by
  constructor
  · simp only [inverseMetric_flrw ha hw, Fin.sum_univ_four]
    have h : |a (p 0)| * |a (p 0)| = a (p 0) ^ 2 := by rw [abs_mul_abs_self, sq]
    simp [normal]
    rw [mul_assoc, h]
    field_simp
  · intro v hv
    simp [normal, hv]

/-- The radiation fluid of density `ρ₀/a⁴` and pressure a third of it, at rest on the slices. -/
def radiation (a : ℝ → ℝ) (K ρ₀ : ℝ) : Coord 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  perfectFluid (flrw a K) (fun p => ρ₀ / a (p 0) ^ 4) (fun p => ρ₀ / a (p 0) ^ 4 / 3) (normal a)

/-- The components of the radiation stress tensor: `T₀₀ = ρ₀/a²`, `T_ij = ρ₀/(3 a² w²) δ_ij`. -/
theorem radiation_apply {a : ℝ → ℝ} {K : ℝ} (ρ₀ : ℝ) {p : Coord 4} (ha : a (p 0) ≠ 0) (k j : Fin 4) :
    radiation a K ρ₀ p k j =
      if k = j then if k = 0 then ρ₀ / a (p 0) ^ 2 else ρ₀ / (3 * a (p 0) ^ 2 * chart K p ^ 2) else 0 := by
  simp only [radiation, perfectFluid, Matrix.of_apply, flrw_apply]
  have h : |a (p 0)| * |a (p 0)| = a (p 0) ^ 2 := by rw [abs_mul_abs_self, sq]
  by_cases hkj : k = j
  · subst hkj
    by_cases hk : k = 0
    · simp only [normal, hk, if_true, neg_mul_neg, h]
      field_simp
      ring
    · simp only [normal, hk, if_true, if_false, mul_zero, zero_add]
      field_simp
  · by_cases hk : k = 0
    · have hj : j ≠ 0 := fun h => hkj (hk.trans h.symm)
      simp [normal, hkj, hj]
    · simp [normal, hkj, hk]

/-! ## The equations -/

/-- A scale factor on `I`: twice continuously differentiable and nowhere zero on the open set `I`. -/
structure IsScale (a : ℝ → ℝ) (I : Set ℝ) : Prop where
  isOpen : IsOpen I
  contDiff : ContDiffOn ℝ 2 a I
  ne_zero : ∀ t ∈ I, a t ≠ 0

theorem IsScale.at {a : ℝ → ℝ} {I : Set ℝ} (h : IsScale a I) {t : ℝ} (ht : t ∈ I) : ContDiffAt ℝ 2 a t :=
  h.contDiff.contDiffAt (h.isOpen.mem_nhds ht)

theorem contDiffAt_deriv {a : ℝ → ℝ} {t : ℝ} (h : ContDiffAt ℝ 2 a t) : ContDiffAt ℝ 1 (deriv a) t :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

theorem contDiffAt_deriv_deriv {a : ℝ → ℝ} {t : ℝ} (h : ContDiffAt ℝ 2 a t) : ContDiffAt ℝ 0 (deriv (deriv a)) t :=
  ((contDiffAt_deriv h).fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const

/-- The constraint `a'² = (Λ a⁴ − 3 K a² + r)/3` at the conformal time `t`. -/
def Constraint (Λ K r : ℝ) (a : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv a t ^ 2 = (Λ * a t ^ 4 - 3 * K * a t ^ 2 + r) / 3

/-- The second-order equation `a'' = (2 Λ a³ − 3 K a)/3` at the conformal time `t`. -/
def SecondOrder (Λ K : ℝ) (a : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv (deriv a) t = (2 * Λ * a t ^ 3 - 3 * K * a t) / 3

section Equations

variable {a : ℝ → ℝ} {I : Set ℝ} {K Λ : ℝ}

/-- Einstein's equations at one point are the two Friedmann equations at its conformal time. -/
theorem einstein_at_iff {κ ρ₀ : ℝ} {p : Coord 4} (hd : ContDiffAt ℝ 2 a (p 0)) (ha : a (p 0) ≠ 0)
    (hw : chart K p ≠ 0) :
    (∀ k j, einsteinTensor (flrw a K) k j p + Λ * flrw a K p k j = κ * radiation a K ρ₀ p k j) ↔
      Constraint Λ K (κ * ρ₀) a (p 0) ∧ SecondOrder Λ K a (p 0) := by
  simp only [einsteinTensor_flrw hd ha hw, flrw_apply, radiation_apply ρ₀ ha, Constraint, SecondOrder]
  generalize deriv (deriv a) (p 0) = A2
  generalize deriv a (p 0) = A1
  generalize chart K p = w at hw ⊢
  generalize a (p 0) = A at ha ⊢
  constructor
  · intro h
    have h0 := h 0 0
    have h1 := h 1 1
    simp only [if_true, one_ne_zero, if_false] at h0 h1
    field_simp at h0 h1
    have hc : A1 ^ 2 = (Λ * A ^ 4 - 3 * K * A ^ 2 + κ * ρ₀) / 3 := by linear_combination h0 / 3
    refine ⟨hc, mul_left_cancel₀ ha ?_⟩
    linear_combination -h1 / 6 + h0 / 6
  · rintro ⟨h0, h1⟩ k j
    by_cases hkj : k = j
    · by_cases hk : k = 0
      · simp only [hkj, if_true, hkj ▸ hk]
        field_simp
        linear_combination 3 * h0
      · have hj : ¬ j = 0 := hkj ▸ hk
        simp only [hkj, if_true, hj, if_false]
        field_simp
        linear_combination 3 * h0 - 6 * A * h1
    · simp [hkj]

/-- **Einstein's equations of the metric with radiation are the Friedmann equations.** For a scale factor `a` on `I`,
Einstein's equations with cosmological constant `Λ`, coupling `κ` and the radiation fluid hold on the chart over `I` iff
`a'² = (Λ a⁴ − 3 K a² + κ ρ₀)/3` and `a'' = (2 Λ a³ − 3 K a)/3` on `I`. -/
theorem einstein_iff (h : IsScale a I) (K Λ κ ρ₀ : ℝ) :
    EinsteinEquation (flrw a K) Λ κ (radiation a K ρ₀) (slab I K) ↔
      ∀ t ∈ I, Constraint Λ K (κ * ρ₀) a t ∧ SecondOrder Λ K a t := by
  constructor
  · intro hE t ht
    have hp := slab_origin ht K
    exact (einstein_at_iff (p := ![t, 0, 0, 0]) (h.at ht) (h.ne_zero t ht) hp.2).1 (hE _ hp)
  · intro hF p hp
    exact (einstein_at_iff (h.at hp.1) (h.ne_zero _ hp.1) hp.2).2 (hF _ hp.1)

/-- The derivative of `a'² − (Λ a⁴ − 3 K a² + r)/3` is `2 a' (a'' − (2 Λ a³ − 3 K a)/3)`. -/
theorem hasDerivAt_constraint (r : ℝ) {t : ℝ} (hd : ContDiffAt ℝ 2 a t) :
    HasDerivAt (fun s => deriv a s ^ 2 - (Λ * a s ^ 4 - 3 * K * a s ^ 2 + r) / 3)
      (2 * deriv a t * (deriv (deriv a) t - (2 * Λ * a t ^ 3 - 3 * K * a t) / 3)) t := by
  have h1 : HasDerivAt a (deriv a t) t := (hd.differentiableAt (by norm_num)).hasDerivAt
  have h2 : HasDerivAt (deriv a) (deriv (deriv a) t) t :=
    ((contDiffAt_deriv hd).differentiableAt (by norm_num)).hasDerivAt
  have h := (h2.fun_pow 2).fun_sub (((((h1.fun_pow 4).const_mul Λ).fun_sub ((h1.fun_pow 2).const_mul (3 * K))).add_const r).div_const 3)
  refine h.congr_deriv ?_
  push_cast
  ring

/-- **The second-order equation follows from the constraint** at every time where `a' ≠ 0`. -/
theorem second_of_constraint {r : ℝ} (h : IsScale a I) (hc : ∀ t ∈ I, Constraint Λ K r a t) {t : ℝ} (ht : t ∈ I)
    (h' : deriv a t ≠ 0) : SecondOrder Λ K a t := by
  have h1 := hasDerivAt_constraint (Λ := Λ) (K := K) r (h.at ht)
  have h2 : (fun s => deriv a s ^ 2 - (Λ * a s ^ 4 - 3 * K * a s ^ 2 + r) / 3) =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
    eventually_of_mem (h.isOpen.mem_nhds ht) fun s hs => sub_eq_zero.2 (hc s hs)
  have h3 := h1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h2)
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero h'))

/-- The second-order equation follows from the constraint on the closure of the times where `a' ≠ 0`. -/
theorem second_of_constraint_closure {r : ℝ} (h : IsScale a I) (hc : ∀ t ∈ I, Constraint Λ K r a t) {t : ℝ}
    (ht : t ∈ I) (h' : t ∈ closure {s | s ∈ I ∧ deriv a s ≠ 0}) : SecondOrder Λ K a t := by
  by_contra hn
  have hA : ContinuousAt a t := (h.at ht).continuousAt
  have hc1 : ContinuousAt (fun s => deriv (deriv a) s - (2 * Λ * a s ^ 3 - 3 * K * a s) / 3) t :=
    (contDiffAt_deriv_deriv (h.at ht)).continuousAt.sub (by fun_prop)
  have hev := hc1.eventually_ne (sub_ne_zero.2 hn)
  obtain ⟨s, hs, hs'⟩ := ((mem_closure_iff_frequently.1 h').and_eventually hev).exists
  exact hs' (sub_eq_zero.2 (second_of_constraint h hc hs.1 hs.2))

/-- **Einstein's equations are the constraint alone** for a scale factor that is constant on no interval, stated as: the
times in `I` where `a' ≠ 0` are dense in `I`. -/
theorem einstein_iff_constraint (h : IsScale a I) (hI : I ⊆ closure {s | s ∈ I ∧ deriv a s ≠ 0}) (K Λ κ ρ₀ : ℝ) :
    EinsteinEquation (flrw a K) Λ κ (radiation a K ρ₀) (slab I K) ↔ ∀ t ∈ I, Constraint Λ K (κ * ρ₀) a t :=
  (einstein_iff h K Λ κ ρ₀).trans ⟨fun hF t ht => (hF t ht).1,
    fun hc t ht => ⟨hc t ht, second_of_constraint_closure h hc ht (hI ht)⟩⟩

/-- **The constraint is conserved**: on a connected `I`, the second-order equation and the constraint at one time give the
constraint at every time. -/
theorem constraint_conserved {r : ℝ} (h : IsScale a I) (hI : IsPreconnected I) (h2 : ∀ t ∈ I, SecondOrder Λ K a t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (h0 : Constraint Λ K r a t₀) : ∀ t ∈ I, Constraint Λ K r a t := by
  intro t ht
  have hd := fun s hs => hasDerivAt_constraint (Λ := Λ) (K := K) r (h.at (t := s) hs)
  have he := h.isOpen.is_const_of_deriv_eq_zero hI (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hd s hs).deriv, sub_eq_zero.2 (h2 s hs)]; simp) ht ht₀
  have h0' := sub_eq_zero.2 h0
  exact sub_eq_zero.1 (he.trans h0')

/-! ## The Einstein metrics of the family -/

/-- **Without matter**: `flrw a K` is an Einstein metric with constant `Λ` iff the two Friedmann equations hold with
`r = 0`. -/
theorem isEinstein_iff (h : IsScale a I) (K Λ : ℝ) :
    IsEinstein (flrw a K) Λ (slab I K) ↔ ∀ t ∈ I, Constraint Λ K 0 a t ∧ SecondOrder Λ K a t := by
  have key : ∀ p ∈ slab I K, (∀ k j, ricci (flrw a K) k j p = Λ * flrw a K p k j) ↔
      Constraint Λ K 0 a (p 0) ∧ SecondOrder Λ K a (p 0) := by
    intro p hp
    have ha := h.ne_zero _ hp.1
    have hw := hp.2
    simp only [ricci_flrw (h.at hp.1) ha hw, flrw_apply, Constraint, SecondOrder]
    generalize deriv (deriv a) (p 0) = A2
    generalize deriv a (p 0) = A1
    generalize chart K p = w at hw ⊢
    generalize a (p 0) = A at ha ⊢
    constructor
    · intro h
      have h0 := h 0 0
      have h1 := h 1 1
      simp only [if_true, one_ne_zero, if_false] at h0 h1
      field_simp at h0 h1
      refine ⟨by linear_combination h1 / 2 + h0 / 6, mul_left_cancel₀ ha ?_⟩
      linear_combination h1 / 2 - h0 / 6
    · rintro ⟨h0, h1⟩ k j
      by_cases hkj : k = j
      · by_cases hk : k = 0
        · simp only [hkj, if_true, hkj ▸ hk]
          field_simp
          linear_combination 3 * h0 - 3 * A * h1
        · have hj : ¬ j = 0 := hkj ▸ hk
          simp only [hkj, if_true, hj, if_false]
          field_simp
          linear_combination h0 + A * h1
      · simp [hkj]
  constructor
  · exact fun hE t ht => (key ![t, 0, 0, 0] (slab_origin ht K)).1 (hE _ (slab_origin ht K))
  · exact fun hF p hp => (key p hp).2 (hF _ hp.1)

end Equations

end RH.GravityLaw.Friedmann
