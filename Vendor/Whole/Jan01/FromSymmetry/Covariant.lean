import Vendor.Whole.Jan01.FromSymmetry.Groups
import Vendor.Whole.Dec24.GravityLaw.Identities.LowDim
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# A law that does not depend on the coordinates, and is linear in the curvature, is Einstein's

* `Cov E`: a law that takes the metric and the curvature at a point and does not depend on the coordinates. `Affine E`: for each metric it is linear in the curvature, up to a table that stands alone.
* **`covariant_three_numbers`**: from three dimensions on, for all metrics of one signature, `E = α Ric + β R g + λ g`, with the same three numbers at every point of every space-time.
* **`empty_is_einstein`**: if moreover the law sees more than a multiple of the metric and its trace sees the curvature, then `E = 0` on a space-time exactly if it is an Einstein metric, with one constant of the law.
* **`what_keeping_adds`**: the divergence of the law is `(α/2 + β)` times the slope of the scalar curvature. So a load that is kept needs `β = −α/2`, Einstein's tensor, or a scalar curvature with no slope.

Used by name: `riemannLow_antisymm_left`, `riemannLow_antisymm_right`, `riemannLow_bianchi_first`, `contracted_bianchi` (`Dec24/GravityLaw/Identities`), `IsLorentzianAt`, `IsEinstein`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FromSymmetry

open Finset Matrix RH.CascadeBoxes RH.GravityLaw RH.GravityLaw.Covariance RH.GravityLaw.Identities
open scoped Topology
attribute [-instance] Classical.decEq Classical.propDecidable

variable {n : ℕ} {ε : Fin n → ℝ}

/-- **No dependence on the coordinates**, at one point. -/
def Cov (E : Mat n → Alg n → Mat n) : Prop := ∀ A g R, IsUnit A.det → E (Aᵀ * g * A) (pull A R) = Aᵀ * E g R * A

/-- **Linear in the curvature**, up to a table that stands alone. -/
def Affine (E : Mat n → Alg n → Mat n) : Prop := ∀ g, ∃ L : Alg n →ₗ[ℝ] Mat n, ∀ R, E g R = L R + E g 0

/-- The metric `g` has the signs `ε` in some frame. -/
def HasSigns (ε : Fin n → ℝ) (g : Mat n) : Prop := ∃ P : Mat n, IsUnit P.det ∧ Pᵀ * g * P = diagonal ε

theorem conj_cancel {P : Mat n} (hP : IsUnit P.det) {M N : Mat n} (h : Pᵀ * M * P = Pᵀ * N * P) : M = N := by
  have u : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).2 hP
  have ut : IsUnit Pᵀ := (Matrix.isUnit_iff_isUnit_det _).2 (by rwa [det_transpose])
  exact ut.mul_left_cancel (u.mul_right_cancel h)

/-- The law in the frame of the signs. -/
theorem covariant_flat (h3 : 3 ≤ n) (hε : ∀ a, ε a * ε a = 1) {E : Mat n → Alg n → Mat n} (hc : Cov E) (ha : Affine E) :
    ∃ α β l : ℝ, ∀ R : Alg n, E (diagonal ε) R = α • ric ε R.1 + (β * scal ε R.1 + l) • diagonal ε := by
  obtain ⟨L, hL⟩ := ha (diagonal ε)
  have hS := enough_special h3 hε
  have k : ∀ M ∈ Special ε, ∀ R, E (diagonal ε) (pull M R) = Mᵀ * E (diagonal ε) R * M := fun M hM R => by
    have := hc M (diagonal ε) R (turn_unit hε hM.1)
    rwa [show Mᵀ * diagonal ε * M = diagonal ε from hM.1] at this
  have k0 : ∀ M ∈ Special ε, Mᵀ * E (diagonal ε) 0 * M = E (diagonal ε) 0 := fun M hM => by rw [← k M hM, map_zero]
  obtain ⟨l, hl⟩ := one_number h3 hε hS k0
  obtain ⟨α, β, hE⟩ := two_numbers h3 hε hS L fun M hM R => by
    have h := k M hM R
    rw [hL, hL R, Matrix.mul_add, Matrix.add_mul, k0 M hM] at h
    exact add_right_cancel h
  exact ⟨α, β, l, fun R => by rw [hL, hE, hl]; module⟩

/-- **Three numbers.** A law that does not depend on the coordinates and is linear in the curvature, with nothing said of the symmetry of its indices or of its being conserved, is `α Ric + β R g + λ g`. -/
theorem covariant_three_numbers (h3 : 3 ≤ n) (hε : ∀ a, ε a * ε a = 1) {E : Mat n → Alg n → Mat n} (hc : Cov E) (ha : Affine E) :
    ∃ α β l : ℝ, ∀ g, HasSigns ε g → ∀ R : Alg n, E g R = α • ricG g R.1 + (β * scG g R.1 + l) • g := by
  obtain ⟨α, β, l, h⟩ := covariant_flat h3 hε hc ha
  refine ⟨α, β, l, fun g ⟨P, hP, e⟩ R => conj_cancel hP ?_⟩
  rw [← hc P g R hP, e, h]
  show α • ric ε (pullT P R.1) + (β * scal ε (pullT P R.1) + l) • diagonal ε = _
  rw [← ricG_diag hε, ← scG_diag hε, ← e, ricG_pull hP, scG_pull hP]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- The converse: each such law does not depend on the coordinates and is linear in the curvature. -/
theorem three_numbers_covariant (α β l : ℝ) : Cov (fun (g : Mat n) (R : Alg n) => α • ricG g R.1 + (β * scG g R.1 + l) • g) := fun A g R hA => by
  show α • ricG _ (pullT A R.1) + (β * scG _ (pullT A R.1) + l) • _ = _
  rw [ricG_pull hA, scG_pull hA]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-! ## On a space-time -/

/-- Time may be called any of the directions. -/
theorem hasSigns_lz {g : MetricField n} {p : Coord n} (h : IsLorentzianAt g p) (i₁ : Fin n) : HasSigns (lz i₁) (g p) := by
  obtain ⟨-, P, i₀, hP, e⟩ := h
  refine ⟨P.submatrix id (Equiv.swap i₀ i₁), ?_, ?_⟩
  · rw [Matrix.det_permute']
    exact ((Int.isUnit_iff.2 (Int.units_eq_one_or _ |>.imp (congrArg Units.val) (congrArg Units.val))).map (Int.castRingHom ℝ)).mul hP
  · have : (P.submatrix id (Equiv.swap i₀ i₁))ᵀ * g p * P.submatrix id (Equiv.swap i₀ i₁) = (Pᵀ * g p * P).submatrix (Equiv.swap i₀ i₁) (Equiv.swap i₀ i₁) := by
      ext a b; rw [conj_apply, Matrix.submatrix_apply, conj_apply]; rfl
    rw [this, e]
    ext a b
    simp only [Matrix.submatrix_apply, diagonal_apply, (Equiv.swap i₀ i₁).injective.eq_iff, lz]
    by_cases hab : a = b
    · subst hab
      have : (Equiv.swap i₀ i₁) a = i₀ ↔ a = i₁ := by rw [← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_left]
      simp [this]
    · simp [hab]

section Fields

variable {g : MetricField n} {V : Set (Coord n)}

/-- **The curvature of a space-time at a point**, with all indices down. -/
def curv (hV : IsOpen V) (hg : IsMetricOn g V) {p : Coord n} (hp : p ∈ V) : Alg n :=
  ⟨fun a b c d => riemannLow g a b c d p, fun a b c d => riemannLow_antisymm_left hV hg hp b a c d, fun a b c d => riemannLow_antisymm_right g a b d c p, fun a b c d => riemannLow_bianchi_first hV hg hp a b c d⟩

theorem ricG_curv (hV : IsOpen V) (hg : IsMetricOn g V) {p : Coord n} (hp : p ∈ V) : ricG (g p) (curv hV hg hp).1 = ricM g p := by
  ext b d
  show ∑ a, ∑ c, (g p)⁻¹ a c * riemannLow g a b c d p = ∑ l, riemann g l b l d p
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [riemann_eq_low hg hp]
  exact sum_congr rfl fun a _ => by rw [show (g p)⁻¹ a c = inverseMetric g p a c from rfl, inverseMetric_symm hg hp a c]

theorem scG_curv (hV : IsOpen V) (hg : IsMetricOn g V) {p : Coord n} (hp : p ∈ V) : scG (g p) (curv hV hg hp).1 = scalarCurvature g p := by
  rw [scG, ricG_curv]; rfl

/-- The law is zero at a point exactly if Ricci's tensor is one number times the metric there. -/
theorem zero_iff (hg : IsMetricOn g V) {p : Coord n} (hp : p ∈ V) {α β : ℝ} (hα : α ≠ 0) (hβ : α + n * β ≠ 0) (l : ℝ) :
    α • ricM g p + (β * scalarCurvature g p + l) • g p = 0 ↔ ∀ k j, ricci g k j p = -l / (α + n * β) * g p k j := by
  have ent : ∀ k j, (α • ricM g p + (β * scalarCurvature g p + l) • g p) k j = α * ricci g k j p + (β * scalarCurvature g p + l) * g p k j := fun k j => rfl
  constructor
  · intro h0
    have e1 : ∀ k j, ricci g k j p = -(β * scalarCurvature g p + l) / α * g p k j := fun k j => by
      have := congrFun (congrFun h0 k) j
      rw [ent, Matrix.zero_apply] at this
      field_simp; linarith
    have e2 := scalarCurvature_of_einstein hg hp e1
    intro k j
    rw [e1 k j]; congr 1
    rw [div_eq_div_iff hα hβ]
    have e3 : (α + n * β) * scalarCurvature g p = -(n * l) := by
      have e4 : α * scalarCurvature g p = n * -(β * scalarCurvature g p + l) :=
        (congrArg (fun x => α * x) e2).trans (by field_simp)
      linear_combination e4
    linear_combination -β * e3
  · intro h0
    have e2 := scalarCurvature_of_einstein hg hp h0
    ext k j
    rw [ent, h0 k j, e2, Matrix.zero_apply]
    field_simp; ring

/-- **Empty space.** Let a law of gravity depend on the metric and the curvature at a point, not on the coordinates, and be linear in the curvature. Let it see something: its value on some curvature is not a multiple of the metric, and its trace is not the same for all curvatures. Then there is one number `c` of the law such that for every space-time the law says nothing is there exactly if `Ric = c g`. -/
theorem empty_is_einstein (h3 : 3 ≤ n) (i₀ : Fin n) {E : Mat n → Alg n → Mat n} (hc : Cov E) (ha : Affine E)
    (sees : ∃ R, ∀ l : ℝ, E (diagonal (lz i₀)) R ≠ l • diagonal (lz i₀)) (trace : ∃ R, ∑ b, lz i₀ b * E (diagonal (lz i₀)) R b b ≠ ∑ b, lz i₀ b * E (diagonal (lz i₀)) 0 b b) :
    ∃ c : ℝ, ∀ (g : MetricField n) (V : Set (Coord n)) (hV : IsOpen V) (hg : IsMetricOn g V), (∀ p ∈ V, IsLorentzianAt g p) → ((∀ p, ∀ hp : p ∈ V, E (g p) (curv hV hg hp) = 0) ↔ IsEinstein g c V) := by
  have hε := lz_sq i₀
  obtain ⟨α, β, l, h⟩ := covariant_three_numbers h3 hε hc ha
  have own : HasSigns (lz i₀) (diagonal (lz i₀) : Mat n) := ⟨1, by simp, by simp⟩
  have hα : α ≠ 0 := fun h0 => by
    obtain ⟨R, hR⟩ := sees
    exact hR _ (by rw [h _ own, h0, zero_smul, zero_add])
  have tr1 : ∀ R : Alg n, ∑ b, lz i₀ b * E (diagonal (lz i₀)) R b b = (α + n * β) * scal (lz i₀) R.1 + n * l := fun R => by
    rw [h _ own, ricG_diag hε, scG_diag hε]
    have e : ∀ b, lz i₀ b * (α • ric (lz i₀) R.1 + (β * scal (lz i₀) R.1 + l) • diagonal (lz i₀) : Mat n) b b = α * (lz i₀ b * ric (lz i₀) R.1 b b) + (β * scal (lz i₀) R.1 + l) := fun b => by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq]; linear_combination (β * scal (lz i₀) R.1 + l) * hε b
    simp only [e, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ∑ b, lz i₀ b * ric (lz i₀) R.1 b b = scal (lz i₀) R.1 from rfl]; ring
  have hβ : α + n * β ≠ 0 := fun h0 => by
    obtain ⟨R, hR⟩ := trace
    exact hR (by rw [tr1, tr1, h0, zero_mul, zero_mul])
  refine ⟨-l / (α + n * β), fun g V hV hg hL => forall₂_congr fun p hp => ?_⟩
  rw [h _ (hasSigns_lz (hL p hp) i₀), ricG_curv, scG_curv]
  exact zero_iff hg hp hα hβ l

/-- **What keeping the load adds.** The divergence of `α Ric + (β R + λ) g` is `(α/2 + β)` times the slope of the scalar curvature. -/
theorem what_keeping_adds (hV : IsOpen V) (hg : IsMetricOn g V) (hs : ∀ q ∈ V, SmoothM 3 g q) (α β l : ℝ) {p : Coord n} (hp : p ∈ V) (j : Fin n) :
    covDiv g (fun q => α • ricM g q + (β * scalarCurvature g q + l) • g q) j p = (α / 2 + β) * coordPartial j (scalarCurvature g) p := by
  have dS := fun q hq => differentiableAt_scalarCurvature hV hg hq (hs q hq)
  have dG : DiffM g p := (hg.smooth p hp).diffM (by norm_num)
  have df : DifferentiableAt ℝ (fun q => β * scalarCurvature g q + l) p := ((dS p hp).const_mul β).add_const l
  have dR : DiffM (ricM g) p := diffM_ricM hg hp (hs p hp)
  have dT : DiffM (fun q => α • ricM g q + (β * scalarCurvature g q + l) • g q) p := fun a b => ((dR a b).const_mul α).add (df.mul (dG a b))
  rw [covDiv_eq_mixedDiv hV hg hp dT]
  have dM' := diffM_ricciMixed hV hg hp (hs p hp)
  have e : (fun q => (g q)⁻¹ * (α • ricM g q + (β * scalarCurvature g q + l) • g q)) =ᶠ[𝓝 p] fun q => α • ricciMixed g q - (-(β * scalarCurvature g q + l)) • (1 : Mat n) := by
    filter_upwards [hV.mem_nhds hp] with q hq
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hg.nondeg q hq)), neg_smul, sub_neg_eq_add]; rfl
  have d1 : DiffM (fun q => α • ricciMixed g q) p := fun a b => (dM' a b).const_mul α
  have d2 : DiffM (fun q => (-(β * scalarCurvature g q + l)) • (1 : Mat n)) p := fun a b => df.neg.mul_const _
  rw [mixedDiv_congr e, mixedDiv_sub d1 d2, mixedDiv_smul_one]
  have c1 : mixedDiv g (fun q => α • ricciMixed g q) j p = α * mixedDiv g (ricciMixed g) j p := by
    have dm : ∀ i, dM i (fun q => α • ricciMixed g q) p = α • dM i (ricciMixed g) p := fun i => by
      ext a b; exact Calculus.coordPartial_const_mul ..
    simp only [mixedDiv, dm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← smul_sub]; rfl
  have c2 : coordPartial j (fun q => -(β * scalarCurvature g q + l)) p = -(β * coordPartial j (scalarCurvature g) p) := by
    have h := ((dS p hp).hasFDerivAt.const_mul β).add_const l |>.neg
    show fderiv ℝ (-fun q => β * scalarCurvature g q + l) p (Pi.single j 1) = _
    rw [h.fderiv]; simp [coordPartial]
  rw [c1, c2, contracted_bianchi hV hg hp (hs p hp) j]; ring

end Fields

end RH.FromSymmetry
