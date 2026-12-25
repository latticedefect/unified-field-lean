import Vendor.Whole.Dec23.ChemicalPotential.HartnollLevel
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The Legendre transform of the charged gas: the free energy of a charge

Tom, 2026-12-24: "Write the join. Hohenberg–Kohn from multiplicityOne and wave_poisson, plus the Legendre transform of grand". In
chemistry the energy is first a function of the potential; Lieb's density functional is its Legendre transform, a function of the
density, and the potential is then the derivative of the functional. Here the gas is the charged pair of `RH.ChemicalPotential`:
`grand t ε μ` is the logarithm of its partition function at the potential `μ`, `|μ| < ε`, and `meanCharge t ε μ` is its derivative
(`RH.ChemicalPotential.hasDerivAt_grand`).

**Every charge has exactly one potential.**
* `meanCharge_strictMonoOn`: the mean charge increases strictly with the potential, by `chargeVar_pos`.
* `exists_potential`: every real number is the mean charge at some potential below the energy (the occupation at the energy `ε − μ`
  is at least `1/(2(ε − μ))` near the edge, `le_tail`).
* `potentialOf t ε q`: the potential of the charge `q`. `potentialOf_spec`, `potentialOf_meanCharge`: it is the inverse of the mean
  charge, a bijection of `ℝ` with the potentials below the energy (`range_potentialOf`).
* `hasDerivAt_potentialOf`: its derivative is `1/chargeVar`, the reciprocal of the response of `RH.ChemicalPotential.hasDerivAt_meanCharge`.

**The free energy.** `free t ε q = μ q − grand t ε μ` at `μ = potentialOf t ε q`.
* **`young`**, `young_lt`, `young_eq_iff`: `μ q − grand t ε μ ≤ free t ε q` for every potential below the energy, with equality only at the
  potential of `q`. **`free_isGreatest`**: `free` is the Legendre transform of `grand`.
* **`grand_isGreatest`**, `grand_eq`: `grand t ε μ` is the greatest of `μ q − free t ε q` over the charges, attained at the mean charge:
  `grand` is the Legendre transform of `free`.
* **`hasDerivAt_free`**: the derivative of the free energy in the charge is the potential.
* `free_strictConvexOn`, `grand_strictConvexOn`: both are strictly convex.
* `free_min`, `free_eq_zero_iff`: the free energy is least at the neutral gas, and only there; `free_zero`: there it is `−grand t ε 0`.

**The closed form and the prime.**
* `exp_grand`: `exp (grand t ε μ) = 1/(1 − 2r cosh(μ/t) + r²)`, `r = e^{−ε/t}`. Poisson's kernel `P_r(θ)` of `HohenbergKohn.lean` is
  `(1 − r²)` times this with `cos θ` in place of `cosh(μ/t)`: the angle is an imaginary potential
  (`RH.ChemicalPotential.hyFactor_charge`).
* **`hyFactor_legendre`**: for Hartnoll and Yang's local factor at the eigenvalue `λ = 2√q cosh m` of a prime `q`, the logarithm of
  the factor is the greatest of `m Q − free 1 ((s − ½) log q) Q` over the charges `Q`.

What is a reading and what is not. That `free` plays Lieb's functional is a reading; the theorems are about `grand` and its transform.
The potential here is real, which is the side `λ ≥ 2√q` of `RH.ChemicalPotential.real_iff_photonic`. The states under Ramanujan's bound
have an imaginary potential (`ramanujan_iff_imaginary`), where `grand` is not convex in the angle (`twist_second_zero`,
`twist_second_pi`); no Legendre transform is taken there. Not here either: the transform over all the primes at once, with the response
between two primes (`joint_response`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFunctional

open Real Set
open RH.ChemicalPotential (grand meanCharge chargeVar hasDerivAt_grand hasDerivAt_meanCharge chargeVar_pos exp_potential)
open OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure (tail tail_nonneg)

variable {t ε : ℝ}

/-! ## 1. The occupation near the edge -/

/-- The occupation decreases with the energy. -/
theorem tail_anti (ht : 0 < t) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : tail t y ≤ tail t x := by
  have hx' : 0 < exp (x / t) - 1 := sub_pos.2 (one_lt_exp_iff.2 (div_pos hx ht))
  have hle : exp (x / t) - 1 ≤ exp (y / t) - 1 := by
    have h1 : x / t ≤ y / t := div_le_div_of_nonneg_right hxy ht.le
    linarith [exp_le_exp.2 h1]
  unfold tail
  exact div_le_div_of_nonneg_right (one_div_le_one_div_of_le hx' hle) ht.le

/-- Near the edge the occupation is at least `1/(2x)`. -/
theorem le_tail (ht : 0 < t) {x : ℝ} (hx : 0 < x) (hxt : x ≤ t / 2) : 1 / (2 * x) ≤ tail t x := by
  have hy0 : 0 < x / t := div_pos hx ht
  have hy1 : x / t ≤ 1 / 2 := by rw [div_le_iff₀ ht]; linarith
  have he : exp (x / t) ≤ 1 / (1 - x / t) := exp_bound_div_one_sub_of_interval hy0.le (by linarith)
  have hpos : 0 < exp (x / t) - 1 := sub_pos.2 (one_lt_exp_iff.2 hy0)
  have h3 : 1 / (1 - x / t) ≤ 1 + 2 * (x / t) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hy0.le (show (0 : ℝ) ≤ 1 - 2 * (x / t) by linarith)]
  have h4 : (exp (x / t) - 1) * t ≤ 2 * (x / t) * t := mul_le_mul_of_nonneg_right (by linarith) ht.le
  rw [show 2 * (x / t) * t = 2 * x by field_simp] at h4
  unfold tail
  rw [div_div, div_le_div_iff₀ (by positivity) (mul_pos hpos ht)]
  linarith

/-! ## 2. Every charge has exactly one potential -/

theorem continuousOn_meanCharge (ht : 0 < t) : ContinuousOn (meanCharge t ε) (Ioo (-ε) ε) := fun _ hμ =>
  (hasDerivAt_meanCharge ht (abs_lt.2 hμ)).continuousAt.continuousWithinAt

/-- **The mean charge increases strictly with the potential.** -/
theorem meanCharge_strictMonoOn (ht : 0 < t) : StrictMonoOn (meanCharge t ε) (Ioo (-ε) ε) :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _) (continuousOn_meanCharge ht) fun μ hμ => by
    rw [interior_Ioo] at hμ
    rw [(hasDerivAt_meanCharge ht (abs_lt.2 hμ)).deriv]
    exact chargeVar_pos ht (abs_lt.2 hμ)

theorem meanCharge_neg (t ε μ : ℝ) : meanCharge t ε (-μ) = -meanCharge t ε μ := by
  unfold meanCharge
  rw [sub_neg_eq_add, ← sub_eq_add_neg]
  ring

theorem meanCharge_zero (t ε : ℝ) : meanCharge t ε 0 = 0 := by
  unfold meanCharge
  simp

theorem exists_potential_of_nonneg (ht : 0 < t) (hε : 0 < ε) {q : ℝ} (hq : 0 ≤ q) :
    ∃ μ, |μ| < ε ∧ meanCharge t ε μ = q := by
  have hT : 0 ≤ tail t ε := tail_nonneg ht hε
  have hB : 0 < q + tail t ε + 1 := by linarith
  have hδ0 : 0 < min (ε / 2) (min (t / 2) (1 / (2 * (q + tail t ε + 1)))) :=
    lt_min (by linarith) (lt_min (by linarith) (by positivity))
  have hδ1 : min (ε / 2) (min (t / 2) (1 / (2 * (q + tail t ε + 1)))) ≤ ε / 2 := min_le_left _ _
  have hδ2 : min (ε / 2) (min (t / 2) (1 / (2 * (q + tail t ε + 1)))) ≤ t / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : min (ε / 2) (min (t / 2) (1 / (2 * (q + tail t ε + 1)))) ≤ 1 / (2 * (q + tail t ε + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  generalize min (ε / 2) (min (t / 2) (1 / (2 * (q + tail t ε + 1)))) = δ at hδ0 hδ1 hδ2 hδ3
  have hbig : q + tail t ε + 1 ≤ tail t δ := by
    refine le_trans ?_ (le_tail ht hδ0 hδ2)
    rw [le_div_iff₀ (by positivity)]
    have h5 := mul_le_mul_of_nonneg_left hδ3 (show (0 : ℝ) ≤ 2 * (q + tail t ε + 1) by positivity)
    rw [mul_one_div_cancel (by positivity)] at h5
    linarith
  have hsmall : tail t (ε + (ε - δ)) ≤ tail t ε := tail_anti ht hε (by linarith)
  have hval : q ≤ meanCharge t ε (ε - δ) := by
    unfold meanCharge
    rw [show ε - (ε - δ) = δ by ring]
    linarith
  have hsub : Icc 0 (ε - δ) ⊆ Ioo (-ε) ε := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨μ, hμ, e⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ ε - δ by linarith) ((continuousOn_meanCharge ht).mono hsub)
    (show q ∈ Icc (meanCharge t ε 0) (meanCharge t ε (ε - δ)) from ⟨by rw [meanCharge_zero]; exact hq, hval⟩)
  exact ⟨μ, abs_lt.2 (hsub hμ), e⟩

/-- **Every charge is the mean charge at some potential below the energy.** -/
theorem exists_potential (ht : 0 < t) (hε : 0 < ε) (q : ℝ) : ∃ μ, |μ| < ε ∧ meanCharge t ε μ = q := by
  rcases le_total 0 q with hq | hq
  · exact exists_potential_of_nonneg ht hε hq
  · obtain ⟨μ, hμ, e⟩ := exists_potential_of_nonneg ht hε (neg_nonneg.2 hq)
    exact ⟨-μ, by rwa [abs_neg], by rw [meanCharge_neg, e, neg_neg]⟩

open Classical in
/-- **The potential of a charge**: the potential below the energy at which the mean charge is `q`. -/
def potentialOf (t ε q : ℝ) : ℝ := if h : ∃ μ, |μ| < ε ∧ meanCharge t ε μ = q then h.choose else 0

theorem potentialOf_spec (ht : 0 < t) (hε : 0 < ε) (q : ℝ) :
    |potentialOf t ε q| < ε ∧ meanCharge t ε (potentialOf t ε q) = q := by
  have h := exists_potential ht hε q
  unfold potentialOf
  rw [dif_pos h]
  exact h.choose_spec

theorem meanCharge_inj (ht : 0 < t) {μ ν : ℝ} (hμ : |μ| < ε) (hν : |ν| < ε) (e : meanCharge t ε μ = meanCharge t ε ν) : μ = ν :=
  (meanCharge_strictMonoOn ht).injOn (abs_lt.1 hμ) (abs_lt.1 hν) e

/-- The potential of the mean charge at `μ` is `μ`. -/
theorem potentialOf_meanCharge (ht : 0 < t) {μ : ℝ} (h : |μ| < ε) : potentialOf t ε (meanCharge t ε μ) = μ := by
  have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg μ) h
  obtain ⟨h1, h2⟩ := potentialOf_spec ht hε (meanCharge t ε μ)
  exact meanCharge_inj ht h1 h h2

theorem potentialOf_strictMono (ht : 0 < t) (hε : 0 < ε) : StrictMono (potentialOf t ε) := fun q₁ q₂ h => by
  obtain ⟨a1, e1⟩ := potentialOf_spec ht hε q₁
  obtain ⟨a2, e2⟩ := potentialOf_spec ht hε q₂
  by_contra hc
  have h3 := (meanCharge_strictMonoOn ht).monotoneOn (abs_lt.1 a2) (abs_lt.1 a1) (not_lt.1 hc)
  rw [e1, e2] at h3
  linarith

/-- The potentials of the charges are all the potentials below the energy. -/
theorem range_potentialOf (ht : 0 < t) (hε : 0 < ε) : range (potentialOf t ε) = Ioo (-ε) ε := by
  ext μ
  constructor
  · rintro ⟨q, rfl⟩
    exact abs_lt.1 (potentialOf_spec ht hε q).1
  · intro h
    exact ⟨meanCharge t ε μ, potentialOf_meanCharge ht (abs_lt.2 h)⟩

theorem continuous_potentialOf (ht : 0 < t) (hε : 0 < ε) : Continuous (potentialOf t ε) :=
  continuous_iff_continuousAt.2 fun q =>
    ((potentialOf_strictMono ht hε).strictMonoOn univ).continuousAt_of_image_mem_nhds Filter.univ_mem (by
      rw [image_univ, range_potentialOf ht hε]
      exact isOpen_Ioo.mem_nhds (abs_lt.1 (potentialOf_spec ht hε q).1))

/-- **The potential responds to the charge by the reciprocal of the gas's response.** -/
theorem hasDerivAt_potentialOf (ht : 0 < t) (hε : 0 < ε) (q : ℝ) :
    HasDerivAt (potentialOf t ε) (chargeVar t ε (potentialOf t ε q))⁻¹ q := by
  obtain ⟨a, -⟩ := potentialOf_spec ht hε q
  exact HasDerivAt.of_local_left_inverse (continuous_potentialOf ht hε).continuousAt (hasDerivAt_meanCharge ht a)
    (chargeVar_pos ht a).ne' (Filter.Eventually.of_forall fun y => (potentialOf_spec ht hε y).2)

/-! ## 3. The free energy of a charge -/

/-- **The free energy of a charge**: the Legendre transform of `grand` in the potential. -/
def free (t ε q : ℝ) : ℝ := potentialOf t ε q * q - grand t ε (potentialOf t ε q)

theorem hasDerivAt_young (ht : 0 < t) (q : ℝ) {x : ℝ} (hx : |x| < ε) :
    HasDerivAt (fun y => y * q - grand t ε y) (q - meanCharge t ε x) x := by
  have h := ((hasDerivAt_id' x).mul_const q).sub (hasDerivAt_grand ht hx)
  rw [one_mul] at h
  exact h

/-- Away from the potential of `q` the inequality is strict. -/
theorem young_lt (ht : 0 < t) (hε : 0 < ε) (q : ℝ) {μ : ℝ} (h : |μ| < ε) (hne : μ ≠ potentialOf t ε q) :
    μ * q - grand t ε μ < free t ε q := by
  obtain ⟨a, e⟩ := potentialOf_spec ht hε q
  have hμ := abs_lt.1 h
  have hm := abs_lt.1 a
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : Icc μ (potentialOf t ε q) ⊆ Ioo (-ε) ε := fun x hx => ⟨by linarith [hx.1, hμ.1], by linarith [hx.2, hm.2]⟩
    have hmono : StrictMonoOn (fun y => y * q - grand t ε y) (Icc μ (potentialOf t ε q)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun x hx => (hasDerivAt_young ht q (abs_lt.2 (hsub hx))).continuousAt.continuousWithinAt) fun x hx => by
          rw [interior_Icc] at hx
          have hx' := hsub (Ioo_subset_Icc_self hx)
          rw [(hasDerivAt_young ht q (abs_lt.2 hx')).deriv, sub_pos]
          exact lt_of_lt_of_eq (meanCharge_strictMonoOn ht hx' hm hx.2) e
    exact hmono (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
  · have hsub : Icc (potentialOf t ε q) μ ⊆ Ioo (-ε) ε := fun x hx => ⟨by linarith [hx.1, hm.1], by linarith [hx.2, hμ.2]⟩
    have hanti : StrictAntiOn (fun y => y * q - grand t ε y) (Icc (potentialOf t ε q) μ) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun x hx => (hasDerivAt_young ht q (abs_lt.2 (hsub hx))).continuousAt.continuousWithinAt) fun x hx => by
          rw [interior_Icc] at hx
          have hx' := hsub (Ioo_subset_Icc_self hx)
          rw [(hasDerivAt_young ht q (abs_lt.2 hx')).deriv, sub_neg]
          exact lt_of_eq_of_lt e.symm (meanCharge_strictMonoOn ht hm hx' hx.1)
    exact hanti (left_mem_Icc.2 hgt.le) (right_mem_Icc.2 hgt.le) hgt

/-- **Young's inequality for the gas**: `μ q − grand t ε μ ≤ free t ε q` for every potential below the energy and every charge. -/
theorem young (ht : 0 < t) (hε : 0 < ε) (q : ℝ) {μ : ℝ} (h : |μ| < ε) : μ * q - grand t ε μ ≤ free t ε q := by
  by_cases hm : μ = potentialOf t ε q
  · rw [hm]
    exact le_of_eq rfl
  · exact (young_lt ht hε q h hm).le

/-- Equality holds exactly at the potential of the charge. -/
theorem young_eq_iff (ht : 0 < t) (hε : 0 < ε) (q : ℝ) {μ : ℝ} (h : |μ| < ε) :
    μ * q - grand t ε μ = free t ε q ↔ μ = potentialOf t ε q := by
  constructor
  · intro e
    by_contra hm
    exact (young_lt ht hε q h hm).ne e
  · intro hm
    rw [hm]
    rfl

/-- **The free energy is the Legendre transform of `grand`**: the greatest of `μ q − grand t ε μ` over the potentials below the
energy. -/
theorem free_isGreatest (ht : 0 < t) (hε : 0 < ε) (q : ℝ) :
    IsGreatest ((fun μ => μ * q - grand t ε μ) '' {μ | |μ| < ε}) (free t ε q) :=
  ⟨⟨potentialOf t ε q, (potentialOf_spec ht hε q).1, rfl⟩, by
    rintro _ ⟨μ, hμ, rfl⟩
    exact young ht hε q hμ⟩

/-- `grand` at a potential is the potential times its mean charge, less the free energy of that charge. -/
theorem grand_eq (ht : 0 < t) {μ : ℝ} (h : |μ| < ε) : grand t ε μ = μ * meanCharge t ε μ - free t ε (meanCharge t ε μ) := by
  unfold free
  rw [potentialOf_meanCharge ht h]
  ring

/-- **`grand` is the Legendre transform of the free energy**: the greatest of `μ q − free t ε q` over the charges, attained at the
mean charge. -/
theorem grand_isGreatest (ht : 0 < t) {μ : ℝ} (h : |μ| < ε) : IsGreatest (range fun q => μ * q - free t ε q) (grand t ε μ) := by
  have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg μ) h
  refine ⟨⟨meanCharge t ε μ, (grand_eq ht h).symm⟩, ?_⟩
  rintro _ ⟨q, rfl⟩
  have h1 := young ht hε q h
  show μ * q - free t ε q ≤ grand t ε μ
  linarith

/-- **The derivative of the free energy in the charge is the potential.** -/
theorem hasDerivAt_free (ht : 0 < t) (hε : 0 < ε) (q : ℝ) : HasDerivAt (free t ε) (potentialOf t ε q) q := by
  obtain ⟨a, e⟩ := potentialOf_spec ht hε q
  have d1 := hasDerivAt_potentialOf ht hε q
  have d2 : HasDerivAt (fun y => grand t ε (potentialOf t ε y))
      (meanCharge t ε (potentialOf t ε q) * (chargeVar t ε (potentialOf t ε q))⁻¹) q := (hasDerivAt_grand ht a).comp q d1
  have d3 : HasDerivAt (fun y => potentialOf t ε y * y - grand t ε (potentialOf t ε y))
      ((chargeVar t ε (potentialOf t ε q))⁻¹ * q + potentialOf t ε q * 1 -
        meanCharge t ε (potentialOf t ε q) * (chargeVar t ε (potentialOf t ε q))⁻¹) q := (d1.mul (hasDerivAt_id' q)).sub d2
  have d4 : HasDerivAt (free t ε) ((chargeVar t ε (potentialOf t ε q))⁻¹ * q + potentialOf t ε q * 1 -
      meanCharge t ε (potentialOf t ε q) * (chargeVar t ε (potentialOf t ε q))⁻¹) q := d3
  exact d4.congr_deriv (by rw [e]; ring)

theorem continuous_free (ht : 0 < t) (hε : 0 < ε) : Continuous (free t ε) :=
  continuous_iff_continuousAt.2 fun q => (hasDerivAt_free ht hε q).continuousAt

/-- **The free energy is strictly convex in the charge.** -/
theorem free_strictConvexOn (ht : 0 < t) (hε : 0 < ε) : StrictConvexOn ℝ univ (free t ε) := by
  have hd : deriv (free t ε) = potentialOf t ε := funext fun q => (hasDerivAt_free ht hε q).deriv
  exact StrictMono.strictConvexOn_univ_of_deriv (continuous_free ht hε) (by rw [hd]; exact potentialOf_strictMono ht hε)

/-- **`grand` is strictly convex in the potential**, below the energy. -/
theorem grand_strictConvexOn (ht : 0 < t) : StrictConvexOn ℝ (Ioo (-ε) ε) (grand t ε) :=
  StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo _ _)
    (fun μ hμ => (hasDerivAt_grand ht (abs_lt.2 hμ)).continuousAt.continuousWithinAt) (by
      rw [interior_Ioo]
      intro x hx y hy hxy
      rw [(hasDerivAt_grand ht (abs_lt.2 hx)).deriv, (hasDerivAt_grand ht (abs_lt.2 hy)).deriv]
      exact meanCharge_strictMonoOn ht hx hy hxy)

/-! ## 4. The neutral gas -/

theorem potentialOf_zero (ht : 0 < t) (hε : 0 < ε) : potentialOf t ε 0 = 0 := by
  have h := potentialOf_meanCharge ht (show |(0 : ℝ)| < ε by rw [abs_zero]; exact hε)
  rwa [meanCharge_zero] at h

/-- The free energy of the neutral gas is `−grand t ε 0`. -/
theorem free_zero (ht : 0 < t) (hε : 0 < ε) : free t ε 0 = -grand t ε 0 := by
  unfold free
  rw [potentialOf_zero ht hε]
  ring

/-- **The free energy is least at the neutral gas.** -/
theorem free_min (ht : 0 < t) (hε : 0 < ε) (q : ℝ) : free t ε 0 ≤ free t ε q := by
  have h := young ht hε q (show |(0 : ℝ)| < ε by rw [abs_zero]; exact hε)
  rw [free_zero ht hε]
  linarith

/-- The least free energy is attained only by the neutral gas. -/
theorem free_eq_zero_iff (ht : 0 < t) (hε : 0 < ε) (q : ℝ) : free t ε q = free t ε 0 ↔ q = 0 := by
  constructor
  · intro e
    by_contra hq
    have h0 : (0 : ℝ) ≠ potentialOf t ε q := fun h => hq (by
      have h2 := (potentialOf_spec ht hε q).2
      rw [← h, meanCharge_zero] at h2
      exact h2.symm)
    have h1 := young_lt ht hε q (show |(0 : ℝ)| < ε by rw [abs_zero]; exact hε) h0
    rw [e, free_zero ht hε] at h1
    linarith
  · intro h
    rw [h]

/-! ## 5. The closed form, and the prime -/

/-- **The gas in closed form**: `exp (grand t ε μ) = 1/(1 − 2r cosh(μ/t) + r²)`, `r = e^{−ε/t}`. Poisson's kernel is `1 − r²` times this at an
imaginary potential. -/
theorem exp_grand (ht : 0 < t) {μ : ℝ} (h : |μ| < ε) :
    exp (grand t ε μ) = (1 - 2 * exp (-(ε / t)) * cosh (μ / t) + exp (-(ε / t)) ^ 2)⁻¹ := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have e1 : exp (-((ε - μ) / t)) = exp (-(ε / t)) * exp (μ / t) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp (-((ε + μ) / t)) = exp (-(ε / t)) * exp (-(μ / t)) := by
    rw [← exp_add]; congr 1; ring
  have hz : exp (μ / t) * exp (-(μ / t)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  unfold grand
  rw [exp_add, exp_potential ht (show 0 < ε - μ by linarith), exp_potential ht (show 0 < ε + μ by linarith), e1, e2, cosh_eq,
    ← mul_inv]
  congr 1
  linear_combination exp (-(ε / t)) ^ 2 * hz

/-- **The local factor of a prime is a Legendre transform.** For Hartnoll and Yang's factor at the eigenvalue `λ = 2√q cosh m`, the
logarithm of the factor is the greatest of `m Q − free 1 ((s − ½) log q) Q` over the charges `Q`. -/
theorem hyFactor_legendre {q : ℕ} (hq : 0 < q) {m s : ℝ} (h : |m| < (s - 1 / 2) * Real.log q) :
    IsGreatest (range fun Q : ℝ => m * Q - free 1 ((s - 1 / 2) * Real.log q) Q)
      (Real.log (RH.BilliardBound.hyFactor q (2 * √(q : ℝ) * Real.cosh m) ((q : ℝ) ^ (-s)))) := by
  rw [RH.ChemicalPotential.hyFactor_potential hq h, Real.log_exp]
  exact grand_isGreatest one_pos h

end RH.DensityFunctional
