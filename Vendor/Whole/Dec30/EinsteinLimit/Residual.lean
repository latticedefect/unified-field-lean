import Vendor.Whole.Dec30.EinsteinLimit.Coord

/-!
# A Gaussian packet nearly solves the Schrödinger equation of the lattice

* `Cut r B χ`: a cut-off that is `1` near `0`, vanishes beyond `r`, and whose derivatives are at most `B ‖ξ‖³`. `exists_cutoff`.
* `Ray c₀ w q q' p p' M M' S' β'`: the equations, at one time, of the centre `q`, the momentum `p`, the width `M`, the action `S` and the amplitude `β` of a packet: Hamilton's equations for
  `c₀ (∑ y² p² + w ∑ d²)`, the linearised equation of the width, and the two phases.
* **`residual_eq`**: the packet along a `Ray` satisfies the Schrödinger equation up to a remainder that is written out.
* **`residual_le`**: the remainder is at most `(K/ħ)(‖ξ‖³ + ħ‖ξ‖)` times the size of `e^{i phs}`, `ξ` the distance to the centre, with `K` depending on bounds of the data only.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter UpperHalfPlane RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.Root

open scoped Topology ContDiff

variable {N : ℕ}

/-! ## 1. The cut-off -/

/-- A cut-off at the radius `r`. -/
structure Cut (r B : ℝ) (χ : (Fin N → ℂ) → ℝ) : Prop where
  smooth : ContDiff ℝ 2 χ
  nonneg : ∀ ξ, 0 ≤ χ ξ
  le_one : ∀ ξ, χ ξ ≤ 1
  one : ∀ ξ, ‖ξ‖ ≤ r / 2 → χ ξ = 1
  zero : ∀ ξ, r ≤ ‖ξ‖ → χ ξ = 0
  B_nonneg : 0 ≤ B
  d1 : ∀ ξ, ‖fderiv ℝ χ ξ‖ ≤ B * ‖ξ‖ ^ 3
  d2 : ∀ ξ (j : Fin N × Bool), |fderiv ℝ (fun ζ => fderiv ℝ χ ζ (bv j)) ξ (bv j)| ≤ B * ‖ξ‖ ^ 3
  d1_zero : ∀ ξ, r < ‖ξ‖ → fderiv ℝ χ ξ = 0
  d2_zero : ∀ ξ (j : Fin N × Bool), r < ‖ξ‖ → fderiv ℝ (fun ζ => fderiv ℝ χ ζ (bv j)) ξ (bv j) = 0

/-- A continuous function with compact support that vanishes near `0` is at most `B ‖ξ‖³`. -/
theorem cube_bound {G : Type*} [NormedAddCommGroup G] {f : (Fin N → ℂ) → G} (hf : Continuous f) {r : ℝ} (hr : 0 < r) (h0 : ∀ ξ, ‖ξ‖ < r / 2 → f ξ = 0)
    (h1 : ∀ ξ, r < ‖ξ‖ → f ξ = 0) : ∃ B, 0 ≤ B ∧ ∀ ξ, ‖f ξ‖ ≤ B * ‖ξ‖ ^ 3 := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin N → ℂ) r).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0 * (2 / r) ^ 3, by positivity, fun ξ => ?_⟩
  by_cases a : ‖ξ‖ < r / 2
  · rw [h0 ξ a, norm_zero]; positivity
  by_cases b : r < ‖ξ‖
  · rw [h1 ξ b, norm_zero]; positivity
  have c := (hC ξ (by simpa using not_lt.1 b)).trans (le_max_left C 0)
  have d : 1 ≤ (2 / r * ‖ξ‖) ^ 3 := one_le_pow₀ (by rw [div_mul_eq_mul_div, le_div_iff₀ hr]; linarith [not_lt.1 a])
  calc _ ≤ max C 0 * 1 := by rw [mul_one]; exact c
    _ ≤ max C 0 * (2 / r * ‖ξ‖) ^ 3 := mul_le_mul_of_nonneg_left d (le_max_right _ _)
    _ = _ := by ring

theorem exists_cutoff {r : ℝ} (hr : 0 < r) : ∃ (B : ℝ) (χ : (Fin N → ℂ) → ℝ), Cut r B χ := by
  let f : ContDiffBump (0 : Fin N → ℂ) := ⟨r / 2, r, by positivity, by linarith⟩
  have hs : ContDiff ℝ ∞ f := f.contDiff
  have s1 : ContDiff ℝ 1 (fderiv ℝ f) := hs.fderiv_right (by norm_cast)
  have s2 : ∀ j : Fin N × Bool, ContDiff ℝ 1 fun ζ => fderiv ℝ f ζ (bv j) := fun j => s1.clm_apply contDiff_const
  have c1 : Continuous (fderiv ℝ f) := s1.continuous
  have c2 : ∀ j : Fin N × Bool, Continuous fun ξ => fderiv ℝ (fun ζ => fderiv ℝ f ζ (bv j)) ξ (bv j) := fun j =>
    ((s2 j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have z1 : ∀ ξ : Fin N → ℂ, ‖ξ‖ < r / 2 → fderiv ℝ f ξ = 0 := fun ξ hξ => by
    have : (f : (Fin N → ℂ) → ℝ) =ᶠ[𝓝 ξ] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hξ] with ζ hζ
      exact f.one_of_mem_closedBall (by simpa using (show ‖ζ‖ < r / 2 from hζ).le)
    rw [this.fderiv_eq]; simp
  have z2 : ∀ ξ : Fin N → ℂ, r < ‖ξ‖ → fderiv ℝ f ξ = 0 := fun ξ hξ => by
    have : (f : (Fin N → ℂ) → ℝ) =ᶠ[𝓝 ξ] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hξ] with ζ hζ
      exact f.zero_of_le_dist (by simpa using (show r < ‖ζ‖ from hζ).le)
    rw [this.fderiv_eq]; simp
  have y1 : ∀ (j : Fin N × Bool) (ξ : Fin N → ℂ), ‖ξ‖ < r / 2 → fderiv ℝ (fun ζ => fderiv ℝ f ζ (bv j)) ξ (bv j) = 0 := fun j ξ hξ => by
    have : (fun ζ => fderiv ℝ f ζ (bv j)) =ᶠ[𝓝 ξ] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hξ] with ζ hζ
      rw [z1 ζ hζ]; rfl
    rw [this.fderiv_eq]; simp
  have y2 : ∀ (j : Fin N × Bool) (ξ : Fin N → ℂ), r < ‖ξ‖ → fderiv ℝ (fun ζ => fderiv ℝ f ζ (bv j)) ξ (bv j) = 0 := fun j ξ hξ => by
    have : (fun ζ => fderiv ℝ f ζ (bv j)) =ᶠ[𝓝 ξ] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hξ] with ζ hζ
      rw [z2 ζ hζ]; rfl
    rw [this.fderiv_eq]; simp
  obtain ⟨B1, hB1, b1⟩ := cube_bound c1 hr z1 z2
  choose B2 hB2 b2 using fun j => cube_bound (c2 j) hr (y1 j) (y2 j)
  have hle : ∀ j, B2 j ≤ B1 + ∑ j, B2 j := fun j => (Finset.single_le_sum (fun j _ => hB2 j) (Finset.mem_univ j)).trans (by linarith)
  have h0 : 0 ≤ ∑ j, B2 j := Finset.sum_nonneg fun j _ => hB2 j
  refine ⟨B1 + ∑ j, B2 j, f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact f.contDiff
  · exact fun _ => f.nonneg
  · exact fun _ => f.le_one
  · exact fun ξ hξ => f.one_of_mem_closedBall (by simpa using hξ)
  · exact fun ξ hξ => f.zero_of_le_dist (by simpa using hξ)
  · linarith
  · exact fun ξ => (b1 ξ).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact fun ξ j => (b2 j ξ).trans (mul_le_mul_of_nonneg_right (hle j) (by positivity))
  · exact z2
  · exact fun ξ j => y2 j ξ

/-! ## 2. The equations of a packet -/

/-- **The equations of a packet at one time.** `c₀ = (n + 1)/2L`, `w = e^{−2t}`; `Y_j` is the height of the centre at the point of the coordinate `j`. -/
structure Ray (c₀ w : ℝ) (q q' : Fin N → ℂ) (p p' : Fin N × Bool → ℝ) (M M' : Fin N × Bool → Fin N × Bool → ℂ) (S' β' : ℂ) : Prop where
  sym : ∀ j k, M j k = M k j
  centre : ∀ j, crd j q' = 2 * c₀ * (q j.1).im ^ 2 * p j
  momentum : ∀ ξ : Fin N → ℂ, ∑ j, p' j * crd j ξ = -(2 * c₀ * ∑ j, (q j.1).im * (ξ j.1).im * p j ^ 2) - c₀ * w * fderiv ℝ cpl q ξ
  width : ∀ ξ : Fin N → ℂ, ∑ j, ∑ k, (crd j ξ : ℂ) * M' j k * (crd k ξ : ℂ) =
    -(2 * c₀ * ∑ j, (((q j.1).im : ℂ) ^ 2 * (∑ k, M j k * (crd k ξ : ℂ)) ^ 2 + 4 * (q j.1).im * (ξ j.1).im * p j * (∑ k, M j k * (crd k ξ : ℂ)) +
      ((ξ j.1).im : ℂ) ^ 2 * (p j : ℂ) ^ 2)) - c₀ * w * (fderiv ℝ (fderiv ℝ cpl) q ξ ξ : ℝ)
  action : S' = ((∑ j, crd j q' * p j - c₀ * ∑ j, (q j.1).im ^ 2 * p j ^ 2 - c₀ * w * cpl q : ℝ) : ℂ)
  amplitude : β' = Complex.I * c₀ * ∑ j, ((q j.1).im : ℂ) ^ 2 * M j j

variable {c₀ w : ℝ} {q q' : Fin N → ℂ} {p p' : Fin N × Bool → ℝ} {M M' : Fin N × Bool → Fin N × Bool → ℂ} {S' β' : ℂ}

/-- The remainder of third order of the coupling. -/
def rem3 (q ξ : Fin N → ℂ) : ℝ := cpl (q + ξ) - cpl q - fderiv ℝ cpl q ξ - 1 / 2 * fderiv ℝ (fderiv ℝ cpl) q ξ ξ

/-- The phase equation holds up to terms of third order, and of first order times `ħ`. -/
theorem Ray.phase (h : Ray c₀ w q q' p p' M M' S' β') (ħ : ℝ) (ξ : Fin N → ℂ) :
    S' + ∑ j, (p' j : ℂ) * (crd j ξ : ℂ) - ∑ j, (crd j q' : ℂ) * mom p M j ξ + 1 / 2 * ∑ j, ∑ k, (crd j ξ : ℂ) * M' j k * (crd k ξ : ℂ) + ħ * β' -
        Complex.I * ħ * c₀ * ∑ j, (((q + ξ) j.1).im : ℂ) ^ 2 * M j j + c₀ * ∑ j, (((q + ξ) j.1).im : ℂ) ^ 2 * mom p M j ξ ^ 2 + c₀ * w * (cpl (q + ξ) : ℂ) =
      c₀ * ∑ j, (2 * (q j.1).im * (ξ j.1).im * (∑ k, M j k * (crd k ξ : ℂ)) ^ 2 + 2 * ((ξ j.1).im : ℂ) ^ 2 * p j * (∑ k, M j k * (crd k ξ : ℂ)) +
        ((ξ j.1).im : ℂ) ^ 2 * (∑ k, M j k * (crd k ξ : ℂ)) ^ 2) + c₀ * w * (rem3 q ξ : ℂ) -
        Complex.I * ħ * c₀ * ∑ j, (2 * (q j.1).im * (ξ j.1).im + ((ξ j.1).im : ℂ) ^ 2) * M j j := by
  have e1 : ∑ j, (p' j : ℂ) * (crd j ξ : ℂ) = -(2 * c₀ * ∑ j, ((q j.1).im : ℂ) * (ξ j.1).im * (p j : ℂ) ^ 2) - c₀ * w * (fderiv ℝ cpl q ξ : ℝ) := by
    have := congrArg (fun x : ℝ => (x : ℂ)) (h.momentum ξ)
    push_cast at this
    exact this
  have e2 : ∑ j, (crd j q' : ℂ) * mom p M j ξ = ∑ j, (crd j q' : ℂ) * p j + 2 * c₀ * ∑ j, ((q j.1).im : ℂ) ^ 2 * p j * (∑ k, M j k * (crd k ξ : ℂ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mom, mul_add, h.centre j]; push_cast; ring
  have him : ∀ i, (((q + ξ) i).im : ℂ) = (q i).im + (ξ i).im := fun i => by simp
  have e3 : ∑ j, (((q + ξ) j.1).im : ℂ) ^ 2 * mom p M j ξ ^ 2 = ∑ j, ((q j.1).im : ℂ) ^ 2 * (p j : ℂ) ^ 2 +
      2 * ∑ j, ((q j.1).im : ℂ) ^ 2 * p j * (∑ k, M j k * (crd k ξ : ℂ)) + 2 * ∑ j, ((q j.1).im : ℂ) * (ξ j.1).im * (p j : ℂ) ^ 2 +
      ∑ j, (((q j.1).im : ℂ) ^ 2 * (∑ k, M j k * (crd k ξ : ℂ)) ^ 2 + 4 * (q j.1).im * (ξ j.1).im * p j * (∑ k, M j k * (crd k ξ : ℂ)) +
      ((ξ j.1).im : ℂ) ^ 2 * (p j : ℂ) ^ 2) +
      ∑ j, (2 * (q j.1).im * (ξ j.1).im * (∑ k, M j k * (crd k ξ : ℂ)) ^ 2 + 2 * ((ξ j.1).im : ℂ) ^ 2 * p j * (∑ k, M j k * (crd k ξ : ℂ)) +
        ((ξ j.1).im : ℂ) ^ 2 * (∑ k, M j k * (crd k ξ : ℂ)) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [him, mom]; ring
  have e4 : ∑ j, (((q + ξ) j.1).im : ℂ) ^ 2 * M j j = ∑ j, ((q j.1).im : ℂ) ^ 2 * M j j + ∑ j, (2 * (q j.1).im * (ξ j.1).im + ((ξ j.1).im : ℂ) ^ 2) * M j j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [him]; ring
  have e5 : (cpl (q + ξ) : ℂ) = rem3 q ξ + cpl q + (fderiv ℝ cpl q ξ : ℝ) + 1 / 2 * (fderiv ℝ (fderiv ℝ cpl) q ξ ξ : ℝ) := by
    rw [rem3]; push_cast; ring
  rw [e1, e2, h.width ξ, e3, e4, e5, h.action, h.amplitude]
  push_cast
  ring

theorem fderiv_shift (f : (Fin N → ℂ) → ℂ) (q x : Fin N → ℂ) : fderiv ℝ (fun ζ => f (ζ - q)) x = fderiv ℝ f (x - q) := by
  simp only [sub_eq_add_neg]
  exact fderiv_comp_add_right (f := f) (-q)

/-- **The packet along a `Ray` satisfies the Schrödinger equation up to a remainder.** The first line is the derivative in the time (`pk_time`) and `i · rate` times the Hamiltonian,
`rate = ħ c₀`, coupling `w/ħ²`. -/
theorem residual_eq (h : Ray c₀ w q q' p p' M M' S' β') {ħ : ℝ} (hħ : 0 < ħ) (S β : ℂ) {χ : (Fin N → ℂ) → ℝ} (hχ : ContDiff ℝ 2 χ) (z : Fin N → ℍ) :
    (-(fderiv ℝ χ (cz z - q) q' : ℝ) + (χ (cz z - q) : ℂ) * (Complex.I * ((S' + ∑ j, (p' j : ℂ) * (crd j (cz z - q) : ℂ) - ∑ j, (crd j q' : ℂ) * mom p M j (cz z - q) +
        1 / 2 * ∑ j, ∑ k, (crd j (cz z - q) : ℂ) * M' j k * (crd k (cz z - q) : ℂ)) / (ħ : ℂ) + β'))) * Complex.exp (Complex.I * phs ħ S β p M (cz z - q)) +
      Complex.I * ((ħ * c₀ : ℝ) : ℂ) * (∑ i, lapAt i (fun ζ => pk ħ S β p M χ (ζ - q)) z + ((w / ħ ^ 2 : ℝ) : ℂ) * (coupling z * pk ħ S β p M χ (cz z - q))) =
    (-(fderiv ℝ χ (cz z - q) q' : ℝ) - Complex.I * ħ * c₀ * ∑ j, ((cz z j.1).im : ℂ) ^ 2 * (fderiv ℝ (fun ζ => fderiv ℝ χ ζ (bv j)) (cz z - q) (bv j) : ℝ) +
      2 * c₀ * ∑ j, ((cz z j.1).im : ℂ) ^ 2 * (fderiv ℝ χ (cz z - q) (bv j) : ℝ) * mom p M j (cz z - q) +
      (χ (cz z - q) : ℂ) * (Complex.I / ħ) * (c₀ * ∑ j, (2 * (q j.1).im * ((cz z - q) j.1).im * (∑ k, M j k * (crd k (cz z - q) : ℂ)) ^ 2 +
        2 * (((cz z - q) j.1).im : ℂ) ^ 2 * p j * (∑ k, M j k * (crd k (cz z - q) : ℂ)) + (((cz z - q) j.1).im : ℂ) ^ 2 * (∑ k, M j k * (crd k (cz z - q) : ℂ)) ^ 2) +
        c₀ * w * (rem3 q (cz z - q) : ℂ) - Complex.I * ħ * c₀ * ∑ j, (2 * (q j.1).im * ((cz z - q) j.1).im + (((cz z - q) j.1).im : ℂ) ^ 2) * M j j)) *
      Complex.exp (Complex.I * phs ħ S β p M (cz z - q)) := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hF : ContDiff ℝ 2 fun ζ => pk ħ S β p M χ (ζ - q) := (contDiff_pk ħ S β p M hχ).comp (contDiff_id.sub contDiff_const)
  rw [← h.phase ħ (cz z - q), add_sub_cancel, sum_lapAt hF, ← cpl_cz]
  set ξ := cz z - q with hξ
  have e1 : ∀ j : Fin N × Bool, fderiv ℝ (fun ζ => fderiv ℝ (fun ζ => pk ħ S β p M χ (ζ - q)) ζ (bv j)) (cz z) (bv j) =
      ((fderiv ℝ (fun ζ => fderiv ℝ χ ζ (bv j)) ξ (bv j) : ℝ) + 2 * (fderiv ℝ χ ξ (bv j) : ℝ) * (Complex.I * (mom p M j ξ / (ħ : ℂ))) +
        (χ ξ : ℂ) * (Complex.I * (M j j / (ħ : ℂ)) - (mom p M j ξ / (ħ : ℂ)) ^ 2)) * Complex.exp (Complex.I * phs ħ S β p M ξ) := fun j => by
    rw [← pk_second ħ S β p h.sym hχ j ξ]
    have a : (fun ζ => fderiv ℝ (fun ζ => pk ħ S β p M χ (ζ - q)) ζ (bv j)) = fun ζ => (fun ζ => fderiv ℝ (pk ħ S β p M χ) ζ (bv j)) (ζ - q) := funext fun ζ => by
      rw [fderiv_shift]
    rw [a, fderiv_shift fun ζ => fderiv ℝ (pk ħ S β p M χ) ζ (bv j)]
  simp only [e1]
  set X := Complex.exp (Complex.I * phs ħ S β p M ξ) with hX
  have e2 : ∑ j : Fin N × Bool, ((cz z j.1).im : ℂ) ^ 2 * (((fderiv ℝ (fun ζ => fderiv ℝ χ ζ (bv j)) ξ (bv j) : ℝ) + 2 * (fderiv ℝ χ ξ (bv j) : ℝ) * (Complex.I * (mom p M j ξ / (ħ : ℂ))) +
        (χ ξ : ℂ) * (Complex.I * (M j j / (ħ : ℂ)) - (mom p M j ξ / (ħ : ℂ)) ^ 2)) * X) =
      (∑ j, ((cz z j.1).im : ℂ) ^ 2 * (fderiv ℝ (fun ζ => fderiv ℝ χ ζ (bv j)) ξ (bv j) : ℝ) + 2 * (Complex.I / ħ) * ∑ j, ((cz z j.1).im : ℂ) ^ 2 * (fderiv ℝ χ ξ (bv j) : ℝ) * mom p M j ξ +
        (χ ξ : ℂ) * (Complex.I / ħ) * ∑ j, ((cz z j.1).im : ℂ) ^ 2 * M j j - (χ ξ : ℂ) / (ħ : ℂ) ^ 2 * ∑ j, ((cz z j.1).im : ℂ) ^ 2 * mom p M j ξ ^ 2) * X := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
    ring
  rw [e2, pk, ← hX]
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-! ## 3. The size of the remainder -/

theorem norm_im_le (x : ℂ) : ‖(x.im : ℂ)‖ ≤ ‖x‖ := by rw [Complex.norm_real]; exact Complex.abs_im_le_norm x

theorem collect {K1 K2 K3 K4 K5 K6 u ħ : ℝ} (k1 : 0 ≤ K1) (k2 : 0 ≤ K2) (k3 : 0 ≤ K3) (k4 : 0 ≤ K4) (k5 : 0 ≤ K5) (k6 : 0 ≤ K6) (hu0 : 0 ≤ u) (hħ : 0 < ħ) (hħ1 : ħ ≤ 1) :
    K1 * u ^ 3 + K2 * u ^ 3 + K3 * u ^ 3 + 1 / ħ * (K4 * u ^ 3 + K5 * u ^ 3 + K6 * (ħ * u)) ≤ (K1 + K2 + K3 + K4 + K5 + K6) / ħ * (u ^ 3 + ħ * u) := by
  have hinv : 1 ≤ 1 / ħ := by rw [le_div_iff₀ hħ]; linarith
  have hu3 : 0 ≤ u ^ 3 := by positivity
  have hħu : 0 ≤ ħ * u := by positivity
  have s2 : K1 * u ^ 3 + K2 * u ^ 3 + K3 * u ^ 3 ≤ 1 / ħ * ((K1 + K2 + K3) * u ^ 3) := by
    have := le_mul_of_one_le_left (show 0 ≤ (K1 + K2 + K3) * u ^ 3 by positivity) hinv
    linarith
  have s3 : (K1 + K2 + K3) * u ^ 3 + (K4 * u ^ 3 + K5 * u ^ 3 + K6 * (ħ * u)) ≤ (K1 + K2 + K3 + K4 + K5 + K6) * (u ^ 3 + ħ * u) := by
    have := mul_nonneg (show 0 ≤ K1 + K2 + K3 + K4 + K5 by positivity) hħu
    have := mul_nonneg k6 hu3
    linarith
  calc _ ≤ 1 / ħ * ((K1 + K2 + K3) * u ^ 3) + 1 / ħ * (K4 * u ^ 3 + K5 * u ^ 3 + K6 * (ħ * u)) := by linarith
    _ = 1 / ħ * ((K1 + K2 + K3) * u ^ 3 + (K4 * u ^ 3 + K5 * u ^ 3 + K6 * (ħ * u))) := by ring
    _ ≤ 1 / ħ * ((K1 + K2 + K3 + K4 + K5 + K6) * (u ^ 3 + ħ * u)) := mul_le_mul_of_nonneg_left s3 (by positivity)
    _ = _ := by ring

/-- The constant of the remainder: `n` coordinates, the constant `c₀` of the Hamiltonian, the bound `A` of the data, the bound `W₀` of `w`, the constant `C₃` of the third-order remainder of the coupling, the constant `B` of the cut-off. -/
def resK (n c₀ A W₀ C₃ B : ℝ) : ℝ := B * A + c₀ * (n * ((A + 1) ^ 2 * B)) + 2 * c₀ * (n * ((A + 1) ^ 2 * B * (A + n * A))) + c₀ * (n * (2 * A * (n * A) ^ 2 + 2 * A * (n * A) + (n * A) ^ 2)) +
  c₀ * W₀ * C₃ + c₀ * (n * ((2 * A + 1) * A))

theorem resK_nonneg {n c₀ A W₀ C₃ B : ℝ} (hn : 0 ≤ n) (hc₀ : 0 ≤ c₀) (hA : 0 ≤ A) (hW : 0 ≤ W₀) (hC : 0 ≤ C₃) (hB : 0 ≤ B) : 0 ≤ resK n c₀ A W₀ C₃ B := by unfold resK; positivity

set_option maxHeartbeats 1000000 in
/-- **The remainder is of third order, and of first order times `ħ`**, with the explicit constant `resK`, and it vanishes beyond the radius of the cut-off. -/
theorem residual_le_resK (N : ℕ) (c₀ A W₀ C₃ : ℝ) {r B : ℝ} (hc₀ : 0 ≤ c₀) (hA : 1 ≤ A) (hW : 0 ≤ W₀) (hC : 0 ≤ C₃) (hr1 : r ≤ 1) (hB : 0 ≤ B) :
    ∀ {q q' : Fin N → ℂ} {p : Fin N × Bool → ℝ} {M : Fin N × Bool → Fin N × Bool → ℂ} {χ : (Fin N → ℂ) → ℝ} {w ħ : ℝ}, Cut r B χ → 0 ≤ w → w ≤ W₀ → 0 < ħ → ħ ≤ 1 →
      ‖q‖ ≤ A → ‖q'‖ ≤ A → (∀ j, |p j| ≤ A) → (∀ j k, ‖M j k‖ ≤ A) → (∀ ξ, ‖ξ‖ ≤ r → |rem3 q ξ| ≤ C₃ * ‖ξ‖ ^ 3) → ∀ ζ : Fin N → ℂ,
      ‖-(fderiv ℝ χ (ζ - q) q' : ℝ) - Complex.I * ħ * c₀ * ∑ j, ((ζ j.1).im : ℂ) ^ 2 * (fderiv ℝ (fun ζ => fderiv ℝ χ ζ (bv j)) (ζ - q) (bv j) : ℝ) +
        2 * c₀ * ∑ j, ((ζ j.1).im : ℂ) ^ 2 * (fderiv ℝ χ (ζ - q) (bv j) : ℝ) * mom p M j (ζ - q) +
        (χ (ζ - q) : ℂ) * (Complex.I / ħ) * (c₀ * ∑ j, (2 * (q j.1).im * ((ζ - q) j.1).im * (∑ k, M j k * (crd k (ζ - q) : ℂ)) ^ 2 +
          2 * (((ζ - q) j.1).im : ℂ) ^ 2 * p j * (∑ k, M j k * (crd k (ζ - q) : ℂ)) + (((ζ - q) j.1).im : ℂ) ^ 2 * (∑ k, M j k * (crd k (ζ - q) : ℂ)) ^ 2) +
          c₀ * w * (rem3 q (ζ - q) : ℂ) - Complex.I * ħ * c₀ * ∑ j, (2 * (q j.1).im * ((ζ - q) j.1).im + (((ζ - q) j.1).im : ℂ) ^ 2) * M j j)‖ ≤
        if ‖ζ - q‖ ≤ r then resK (Fintype.card (Fin N × Bool) : ℕ) c₀ A W₀ C₃ B / ħ * (‖ζ - q‖ ^ 3 + ħ * ‖ζ - q‖) else 0 := by
  set n : ℝ := ((Fintype.card (Fin N × Bool) : ℕ) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hbv : ∀ j : Fin N × Bool, ‖bv j‖ ≤ 1 := fun j => by
    rw [bv, Pi.norm_single]; split_ifs <;> simp
  set K1 := B * A with hK1
  set K2 := c₀ * (n * ((A + 1) ^ 2 * B)) with hK2
  set K3 := 2 * c₀ * (n * ((A + 1) ^ 2 * B * (A + n * A))) with hK3
  set K4 := c₀ * (n * (2 * A * (n * A) ^ 2 + 2 * A * (n * A) + (n * A) ^ 2)) with hK4
  set K5 := c₀ * W₀ * C₃ with hK5
  set K6 := c₀ * (n * ((2 * A + 1) * A)) with hK6
  intro q q' p M χ w ħ hχ hw0 hw hħ hħ1 hq hq' hp hM h3 ζ
  set ξ := ζ - q with hξ
  have hħn : ‖(ħ : ℂ)‖ = ħ := by rw [Complex.norm_real, Real.norm_of_nonneg hħ.le]
  have hcn : ‖(c₀ : ℂ)‖ = c₀ := by rw [Complex.norm_real, Real.norm_of_nonneg hc₀]
  set u := ‖ξ‖ with hu
  have hu0 : 0 ≤ u := norm_nonneg _
  by_cases hur : r < u
  · have a1 : fderiv ℝ χ ξ = 0 := hχ.d1_zero ξ hur
    have a2 : ∀ j : Fin N × Bool, fderiv ℝ (fun ζ => fderiv ℝ χ ζ (bv j)) ξ (bv j) = 0 := fun j => hχ.d2_zero ξ j hur
    have a3 : χ ξ = 0 := hχ.zero ξ hur.le
    rw [if_neg (not_le.2 hur)]
    simp only [a1, a2, a3, ContinuousLinearMap.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul, Finset.sum_const_zero, neg_zero, sub_zero, add_zero, norm_zero, le_refl]
  have hur : u ≤ r := not_lt.1 hur
  rw [if_pos hur]
  have hu1 : u ≤ 1 := hur.trans hr1
  have sum_le : ∀ (f : Fin N × Bool → ℂ) (c : ℝ), (∀ j, ‖f j‖ ≤ c) → ‖∑ j, f j‖ ≤ n * c := fun f c hf => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hf j).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hU : ∀ j, ‖∑ k, M j k * (crd k ξ : ℂ)‖ ≤ n * A * u := fun j => by
    refine (sum_le _ (A * u) fun k => ?_).trans (le_of_eq (by ring))
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hM j k) (abs_crd_le k ξ) (norm_nonneg _) (by linarith)
  have hη : ∀ j : Fin N × Bool, ‖((ξ j.1).im : ℂ)‖ ≤ u := fun j => (norm_im_le _).trans (norm_le_pi_norm ξ j.1)
  have hY : ∀ j : Fin N × Bool, ‖((q j.1).im : ℂ)‖ ≤ A := fun j => (norm_im_le _).trans ((norm_le_pi_norm q j.1).trans hq)
  have hy : ∀ j : Fin N × Bool, ‖((ζ j.1).im : ℂ)‖ ≤ A + 1 := fun j => by
    have e : ζ = q + ξ := by rw [hξ]; abel
    refine (norm_im_le _).trans ((norm_le_pi_norm ζ j.1).trans ?_)
    rw [e]; exact (norm_add_le _ _).trans (add_le_add hq hu1)
  have hpc : ∀ j, ‖(p j : ℂ)‖ ≤ A := fun j => by rw [Complex.norm_real]; exact hp j
  have hP : ∀ j, ‖mom p M j ξ‖ ≤ A + n * A := fun j => by
    refine (norm_add_le _ _).trans (add_le_add (hpc j) ((hU j).trans ?_))
    exact mul_le_of_le_one_right (by positivity) hu1
  have hA0 : 0 ≤ A := by linarith
  -- the six terms
  have t1 : ‖((fderiv ℝ χ ξ q' : ℝ) : ℂ)‖ ≤ K1 * u ^ 3 := by
    rw [Complex.norm_real]
    refine ((fderiv ℝ χ ξ).le_opNorm q').trans ?_
    calc _ ≤ B * u ^ 3 * A := mul_le_mul (hχ.d1 ξ) hq' (norm_nonneg _) (by positivity)
      _ = _ := by rw [hK1]; ring
  have t2 : ‖Complex.I * ħ * c₀ * ∑ j, ((ζ j.1).im : ℂ) ^ 2 * (fderiv ℝ (fun ζ => fderiv ℝ χ ζ (bv j)) ξ (bv j) : ℝ)‖ ≤ K2 * u ^ 3 := by
    have a := sum_le (fun j => ((ζ j.1).im : ℂ) ^ 2 * (fderiv ℝ (fun ζ => fderiv ℝ χ ζ (bv j)) ξ (bv j) : ℝ)) ((A + 1) ^ 2 * (B * u ^ 3)) fun j => by
      rw [norm_mul, norm_pow, Complex.norm_real (fderiv ℝ (fun ζ => fderiv ℝ χ ζ (bv j)) ξ (bv j))]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hy j) 2) (hχ.d2 ξ j) (norm_nonneg _) (by positivity)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, hħn, hcn]
    calc ħ * c₀ * _ ≤ 1 * c₀ * (n * ((A + 1) ^ 2 * (B * u ^ 3))) := by gcongr
      _ = _ := by rw [hK2]; ring
  have t3 : ‖2 * (c₀ : ℂ) * ∑ j, ((ζ j.1).im : ℂ) ^ 2 * (fderiv ℝ χ ξ (bv j) : ℝ) * mom p M j ξ‖ ≤ K3 * u ^ 3 := by
    have a := sum_le (fun j => ((ζ j.1).im : ℂ) ^ 2 * (fderiv ℝ χ ξ (bv j) : ℝ) * mom p M j ξ) ((A + 1) ^ 2 * (B * u ^ 3) * (A + n * A)) fun j => by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real (fderiv ℝ χ ξ (bv j))]
      have b : ‖fderiv ℝ χ ξ (bv j)‖ ≤ B * u ^ 3 := ((fderiv ℝ χ ξ).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hbv j)).trans (hχ.d1 ξ))
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hy j) 2) b (norm_nonneg _) (by positivity)) (hP j) (norm_nonneg _) (by positivity)
    rw [norm_mul, norm_mul, hcn, show ‖(2 : ℂ)‖ = 2 by simp]
    calc 2 * c₀ * _ ≤ 2 * c₀ * (n * ((A + 1) ^ 2 * (B * u ^ 3) * (A + n * A))) := by gcongr
      _ = _ := by rw [hK3]; ring
  have t4 : ‖(c₀ : ℂ) * ∑ j, (2 * (q j.1).im * (ξ j.1).im * (∑ k, M j k * (crd k ξ : ℂ)) ^ 2 + 2 * ((ξ j.1).im : ℂ) ^ 2 * p j * (∑ k, M j k * (crd k ξ : ℂ)) +
      ((ξ j.1).im : ℂ) ^ 2 * (∑ k, M j k * (crd k ξ : ℂ)) ^ 2)‖ ≤ K4 * u ^ 3 := by
    have a := sum_le (fun j => 2 * (q j.1).im * (ξ j.1).im * (∑ k, M j k * (crd k ξ : ℂ)) ^ 2 + 2 * ((ξ j.1).im : ℂ) ^ 2 * p j * (∑ k, M j k * (crd k ξ : ℂ)) +
      ((ξ j.1).im : ℂ) ^ 2 * (∑ k, M j k * (crd k ξ : ℂ)) ^ 2) ((2 * A * (n * A) ^ 2 + 2 * A * (n * A) + (n * A) ^ 2) * u ^ 3) fun j => by
      have b1 : ‖2 * ((q j.1).im : ℂ) * (ξ j.1).im * (∑ k, M j k * (crd k ξ : ℂ)) ^ 2‖ ≤ 2 * A * u * (n * A * u) ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by simp]
        have := hY j; have := hη j; have := hU j
        gcongr
      have b2 : ‖2 * ((ξ j.1).im : ℂ) ^ 2 * p j * (∑ k, M j k * (crd k ξ : ℂ))‖ ≤ 2 * u ^ 2 * A * (n * A * u) := by
        rw [norm_mul, norm_mul, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by simp]
        have := hpc j; have := hη j; have := hU j
        gcongr
      have b3 : ‖((ξ j.1).im : ℂ) ^ 2 * (∑ k, M j k * (crd k ξ : ℂ)) ^ 2‖ ≤ u ^ 2 * (n * A * u) ^ 2 := by
        rw [norm_mul, norm_pow, norm_pow]
        have := hη j; have := hU j
        gcongr
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3).trans ?_)
      have b4 : u ^ 2 * (n * A * u) ^ 2 ≤ (n * A) ^ 2 * u ^ 3 := by
        calc _ = (n * A) ^ 2 * u ^ 3 * u := by ring
          _ ≤ (n * A) ^ 2 * u ^ 3 * 1 := by gcongr
          _ = _ := by ring
      calc _ ≤ 2 * A * u * (n * A * u) ^ 2 + 2 * u ^ 2 * A * (n * A * u) + (n * A) ^ 2 * u ^ 3 := by gcongr
        _ = _ := by ring
    rw [norm_mul, hcn]
    calc c₀ * _ ≤ c₀ * (n * ((2 * A * (n * A) ^ 2 + 2 * A * (n * A) + (n * A) ^ 2) * u ^ 3)) := by gcongr
      _ = _ := by rw [hK4]; ring
  have t5 : ‖(c₀ : ℂ) * w * (rem3 q ξ : ℂ)‖ ≤ K5 * u ^ 3 := by
    rw [norm_mul, norm_mul, hcn, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hw0]
    have := h3 ξ hur
    calc c₀ * w * _ ≤ c₀ * W₀ * (C₃ * u ^ 3) := by gcongr; exact this
      _ = _ := by rw [hK5]; ring
  have t6 : ‖Complex.I * ħ * c₀ * ∑ j, (2 * (q j.1).im * (ξ j.1).im + ((ξ j.1).im : ℂ) ^ 2) * M j j‖ ≤ K6 * (ħ * u) := by
    have a := sum_le (fun j => (2 * (q j.1).im * (ξ j.1).im + ((ξ j.1).im : ℂ) ^ 2) * M j j) ((2 * A + 1) * u * A) fun j => by
      rw [norm_mul]
      refine mul_le_mul ?_ (hM j j) (norm_nonneg _) (by positivity)
      have b1 : ‖2 * ((q j.1).im : ℂ) * (ξ j.1).im‖ ≤ 2 * A * u := by
        rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]
        have := hY j; have := hη j
        gcongr
      have b2 : ‖((ξ j.1).im : ℂ) ^ 2‖ ≤ u := by
        rw [norm_pow]
        calc _ ≤ u ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hη j) 2
          _ ≤ u := by nlinarith
      exact (norm_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq (by ring)))
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, hħn, hcn]
    calc ħ * c₀ * _ ≤ ħ * c₀ * (n * ((2 * A + 1) * u * A)) := by gcongr
      _ = _ := by rw [hK6]; ring
  have t7 : ‖(χ ξ : ℂ) * (Complex.I / ħ)‖ ≤ 1 / ħ := by
    rw [norm_mul, norm_div, Complex.norm_I, hħn, Complex.norm_real, Real.norm_of_nonneg (hχ.nonneg ξ)]
    exact mul_le_of_le_one_left (by positivity) (hχ.le_one ξ)
  have s1 := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_neg _).le.trans t1) t2)) t3))
    ((norm_mul_le _ _).trans (mul_le_mul t7 ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t4 t5)) t6)) (norm_nonneg _) (by positivity))))
  refine s1.trans ?_
  have k1 : 0 ≤ K1 := by positivity
  have k2 : 0 ≤ K2 := by positivity
  have k3 : 0 ≤ K3 := by positivity
  have k4 : 0 ≤ K4 := by positivity
  have k5 : 0 ≤ K5 := by positivity
  have k6 : 0 ≤ K6 := by positivity
  exact collect k1 k2 k3 k4 k5 k6 hu0 hħ hħ1

/-- **The remainder is of third order, and of first order times `ħ`**, uniformly in the data. -/
theorem residual_le (N : ℕ) (c₀ A W₀ C₃ : ℝ) {r B : ℝ} (hc₀ : 0 ≤ c₀) (hA : 1 ≤ A) (hW : 0 ≤ W₀) (hC : 0 ≤ C₃) (hr1 : r ≤ 1) (hB : 0 ≤ B) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {q q' : Fin N → ℂ} {p : Fin N × Bool → ℝ} {M : Fin N × Bool → Fin N × Bool → ℂ} {χ : (Fin N → ℂ) → ℝ} {w ħ : ℝ}, Cut r B χ → 0 ≤ w → w ≤ W₀ → 0 < ħ → ħ ≤ 1 →
      ‖q‖ ≤ A → ‖q'‖ ≤ A → (∀ j, |p j| ≤ A) → (∀ j k, ‖M j k‖ ≤ A) → (∀ ξ, ‖ξ‖ ≤ r → |rem3 q ξ| ≤ C₃ * ‖ξ‖ ^ 3) → ∀ ζ : Fin N → ℂ,
      ‖-(fderiv ℝ χ (ζ - q) q' : ℝ) - Complex.I * ħ * c₀ * ∑ j, ((ζ j.1).im : ℂ) ^ 2 * (fderiv ℝ (fun ζ => fderiv ℝ χ ζ (bv j)) (ζ - q) (bv j) : ℝ) +
        2 * c₀ * ∑ j, ((ζ j.1).im : ℂ) ^ 2 * (fderiv ℝ χ (ζ - q) (bv j) : ℝ) * mom p M j (ζ - q) +
        (χ (ζ - q) : ℂ) * (Complex.I / ħ) * (c₀ * ∑ j, (2 * (q j.1).im * ((ζ - q) j.1).im * (∑ k, M j k * (crd k (ζ - q) : ℂ)) ^ 2 +
          2 * (((ζ - q) j.1).im : ℂ) ^ 2 * p j * (∑ k, M j k * (crd k (ζ - q) : ℂ)) + (((ζ - q) j.1).im : ℂ) ^ 2 * (∑ k, M j k * (crd k (ζ - q) : ℂ)) ^ 2) +
          c₀ * w * (rem3 q (ζ - q) : ℂ) - Complex.I * ħ * c₀ * ∑ j, (2 * (q j.1).im * ((ζ - q) j.1).im + (((ζ - q) j.1).im : ℂ) ^ 2) * M j j)‖ ≤
        K / ħ * (‖ζ - q‖ ^ 3 + ħ * ‖ζ - q‖) := by
  refine ⟨resK (Fintype.card (Fin N × Bool) : ℕ) c₀ A W₀ C₃ B, resK_nonneg (Nat.cast_nonneg _) hc₀ (by linarith) hW hC hB, ?_⟩
  intro q q' p M χ w ħ hχ hw0 hw hħ hħ1 hq hq' hp hM h3 ζ
  refine (residual_le_resK N c₀ A W₀ C₃ hc₀ hA hW hC hr1 hB hχ hw0 hw hħ hħ1 hq hq' hp hM h3 ζ).trans ?_
  have := resK_nonneg (n := ((Fintype.card (Fin N × Bool) : ℕ) : ℝ)) (Nat.cast_nonneg _) hc₀ (show 0 ≤ A by linarith) hW hC hB
  split_ifs
  · exact le_rfl
  · positivity

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.exists_cutoff
#print axioms RH.GravityLaw.EinsteinLimit.residual_eq
#print axioms RH.GravityLaw.EinsteinLimit.residual_le
#print axioms RH.GravityLaw.EinsteinLimit.residual_le_resK
