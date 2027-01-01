import Vendor.Whole.Jan01.ShrinkingPair.Holonomy
import Vendor.Whole.Dec31.SixBodies.SixBodies

/-!
# The ring: any number of equal bodies that circle for ever under Newton's pull, and from three on send no wave

Tom, 2027-01-01: "the wave interfence we have that directed from the body". `Holonomy.ring_silent` says that three or more equal bodies in a ring of constant size send no gravitational wave by the quadrupole formula. Here the ring is a motion that Newton's pull makes.

* **`ring_pull`**: on `N` equal bodies at the corners of a regular polygon the pull of all the others is along the line to the centre, `M S/r²` with `S = ½ Σ 1/|ξʲ − 1|` (`ringSum`).
* **`ring_moves`**: so they circle at the rate `Ω² r³ = M S` for ever, without a collision (`RH.ColeyProblems.IsNBodySolution` for every time).
* **`silent_ring`**: for every `N ≥ 3`, mass and size there is such a motion, and the quadrupole wave of it is zero in every direction. For two bodies the wave is that of `RH.PairWaves.face_on`, not zero.

**What it teaches.** The same bodies that under Newton's law can fly off to infinity in a finite time can also circle for ever and, by interference alone, be silent at the order at which a pair is loud.

**Triviality check.** The polygon is Lagrange's for three and Maxwell's for the ring of Saturn. The proof is the symmetry of the roots of one: turned by `ξ` and read backwards the ring is the same ring.

**Not here.** That the ring is stable: it is not expected to be. The finer waves, from the order `N` on, are not zero.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.Ring

open Set RH.ColeyProblems RH.SixBodies RH.GravityLaw RH.GravityLaw.Linearised RH.PairWaves RH.ShrinkingPair.Holonomy
open Polynomial (nthRootsFinset mem_nthRootsFinset)

/-! ## 1. Sums over the roots of one -/

/-- Half the sum of one over the distances from one corner to the others, in a ring of radius one. -/
def ringSum (N : ℕ) : ℝ := 1 / 2 * ∑ z ∈ nthRootsFinset N (1 : ℂ), ‖z - 1‖⁻¹

variable {N : ℕ} {ξ : ℂ}

theorem sum_roots (hN : 0 < N) (hξ : IsPrimitiveRoot ξ N) {A : Type*} [AddCommMonoid A] (f : ℂ → A) : ∑ j : Fin N, f (ξ ^ (j : ℕ)) = ∑ z ∈ nthRootsFinset N (1 : ℂ), f z := by
  have : NeZero N := ⟨hN.ne'⟩
  refine Finset.sum_bij (fun j _ => ξ ^ (j : ℕ)) (fun j _ => ?_) (fun i _ j _ h => Fin.ext (hξ.pow_inj i.2 j.2 h)) (fun z hz => ?_) fun _ _ => rfl
  · rw [mem_nthRootsFinset hN, ← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow]
  · obtain ⟨i, hi, h⟩ := hξ.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hN 1).1 hz)
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, h⟩

theorem root_norm (hN : 0 < N) {z : ℂ} (hz : z ∈ nthRootsFinset N (1 : ℂ)) : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hN 1).1 hz) hN.ne'

/-- The pull at the corner `1` of a ring of radius one. -/
theorem pull_one (hN : 0 < N) : ∑ z ∈ nthRootsFinset N (1 : ℂ), ((‖z - 1‖ ^ 3)⁻¹ : ℝ) • (z - 1) = -(ringSum N : ℂ) := by
  have hc : (starRingEnd ℂ) (∑ z ∈ nthRootsFinset N (1 : ℂ), ((‖z - 1‖ ^ 3)⁻¹ : ℝ) • (z - 1)) = ∑ z ∈ nthRootsFinset N (1 : ℂ), ((‖z - 1‖ ^ 3)⁻¹ : ℝ) • (z - 1) := by
    rw [map_sum]
    refine Finset.sum_nbij' (starRingEnd ℂ) (starRingEnd ℂ) ?_ ?_ (fun z _ => Complex.conj_conj z) (fun z _ => Complex.conj_conj z) fun z _ => ?_
    · intro z hz; rw [mem_nthRootsFinset hN] at hz ⊢; rw [← map_pow, hz, map_one]
    · intro z hz; rw [mem_nthRootsFinset hN] at hz ⊢; rw [← map_pow, hz, map_one]
    · have e : (starRingEnd ℂ) z - 1 = (starRingEnd ℂ) (z - 1) := by simp
      rw [e, Complex.norm_conj, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
  have hr : (∑ z ∈ nthRootsFinset N (1 : ℂ), ((‖z - 1‖ ^ 3)⁻¹ : ℝ) • (z - 1)).re = -ringSum N := by
    rw [Complex.re_sum, ringSum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    rcases eq_or_ne z 1 with rfl | h1
    · simp
    · have h0 : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
      have h2 : (z - 1).re = -(‖z - 1‖ ^ 2 / 2) := by
        have a1 : ‖z‖ ^ 2 = 1 := by rw [root_norm hN hz, one_pow]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at a1
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
        linear_combination (1 / 2 : ℝ) * a1
      rw [Complex.smul_re, h2, smul_eq_mul]
      field_simp
  rw [← Complex.conj_eq_iff_re.1 hc, hr]; push_cast; ring

/-- The pull at any corner. -/
theorem pull_corner (hN : 0 < N) {w : ℂ} (hw : w ∈ nthRootsFinset N (1 : ℂ)) : ∑ z ∈ nthRootsFinset N (1 : ℂ), ((‖z - w‖ ^ 3)⁻¹ : ℝ) • (z - w) = -(ringSum N : ℂ) * w := by
  have h0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [root_norm hN hw]; exact one_ne_zero)
  have hw' := (mem_nthRootsFinset hN 1).1 hw
  rw [← pull_one hN, Finset.sum_mul]
  refine (Finset.sum_nbij' (· * w) (· * w⁻¹) ?_ ?_ (fun z _ => mul_inv_cancel_right₀ h0 z) (fun z _ => inv_mul_cancel_right₀ h0 z) fun z _ => ?_).symm
  · intro z hz; rw [mem_nthRootsFinset hN] at hz ⊢; rw [mul_pow, hz, hw', one_mul]
  · intro z hz; rw [mem_nthRootsFinset hN] at hz ⊢; rw [mul_pow, inv_pow, hz, hw', inv_one, one_mul]
  · have e : z * w - w = (z - 1) * w := by ring
    rw [e, norm_mul, root_norm hN hw, mul_one, smul_mul_assoc]

theorem ringSum_pos (hN : 2 ≤ N) : 0 < ringSum N := by
  have h0 : 0 < N := by omega
  have hξ := Complex.isPrimitiveRoot_exp N h0.ne'
  refine mul_pos (by norm_num) (Finset.sum_pos' (fun z _ => inv_nonneg.2 (norm_nonneg _)) ⟨_, (mem_nthRootsFinset h0 1).2 hξ.pow_eq_one, inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 (hξ.ne_one (by omega))))⟩)

/-! ## 2. The ring in space -/

/-- The plane of the first two axes, as the complex numbers. -/
def plane : ℂ →ₗᵢ[ℝ] E3 where
  toFun z := WithLp.toLp 2 ![z.re, z.im, 0]
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' c z := by ext i; fin_cases i <;> simp
  norm_map' z := by
    show ‖(WithLp.toLp 2 ![z.re, z.im, 0] : E3)‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; ring

/-- The place of body `j` of the ring at the time `t`. -/
def corner (N : ℕ) (ξ : ℂ) (r Ω t : ℝ) (j : Fin N) : E3 := plane (r * Complex.exp ((Ω * t : ℝ) * Complex.I) * ξ ^ (j : ℕ))

/-- Its velocity. -/
def cornerVel (N : ℕ) (ξ : ℂ) (r Ω t : ℝ) (j : Fin N) : E3 := plane (Ω * Complex.I * (r * Complex.exp ((Ω * t : ℝ) * Complex.I)) * ξ ^ (j : ℕ))

/-- **On the ring the pull of all the others is towards the centre**, the same for every body. -/
theorem ring_pull (hN : 0 < N) (hξ : IsPrimitiveRoot ξ N) (M : ℝ) {ρ : ℂ} (j : Fin N) :
    accel (fun _ : Fin N => M) (fun i => plane (ρ * ξ ^ (i : ℕ))) j = plane (-((M * ringSum N / ‖ρ‖ ^ 3 : ℝ) : ℂ) * (ρ * ξ ^ (j : ℕ))) := by
  have hj : ξ ^ (j : ℕ) ∈ nthRootsFinset N (1 : ℂ) := (mem_nthRootsFinset hN 1).2 (by rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow])
  have e : ∀ i : Fin N, M • ((‖plane (ρ * ξ ^ (i : ℕ)) - plane (ρ * ξ ^ (j : ℕ))‖ ^ 3)⁻¹ • (plane (ρ * ξ ^ (i : ℕ)) - plane (ρ * ξ ^ (j : ℕ)))) =
      plane ((M * (‖ρ‖ ^ 3)⁻¹ : ℝ) • (ρ * ((‖ξ ^ (i : ℕ) - ξ ^ (j : ℕ)‖ ^ 3)⁻¹ • (ξ ^ (i : ℕ) - ξ ^ (j : ℕ))))) := fun i => by
    rw [← map_sub, LinearIsometry.norm_map, ← mul_sub, norm_mul, mul_pow, mul_inv, smul_smul, ← LinearIsometry.map_smul]
    congr 1
    simp only [Complex.real_smul]; push_cast; ring
  rw [accel_eq]
  simp only [e]
  rw [← map_sum, ← Finset.smul_sum, ← Finset.mul_sum, sum_roots hN hξ fun z => (‖z - ξ ^ (j : ℕ)‖ ^ 3)⁻¹ • (z - ξ ^ (j : ℕ)), pull_corner hN hj]
  congr 1
  rw [Complex.real_smul]; push_cast; ring

/-- **Equal bodies in a ring circle for ever under Newton's pull**, at the rate `Ω² r³ = M S`. -/
theorem ring_moves (hN : 0 < N) (hξ : IsPrimitiveRoot ξ N) {M r Ω : ℝ} (hr : 0 < r) (hΩ : Ω ^ 2 * r ^ 3 = M * ringSum N) (T : ℝ) :
    IsNBodySolution (fun _ : Fin N => M) T (corner N ξ r Ω 0) (cornerVel N ξ r Ω 0) (corner N ξ r Ω) (cornerVel N ξ r Ω) := by
  refine ⟨rfl, rfl, fun t _ => ⟨fun i j hij h => hij ?_, ?_, ?_⟩⟩
  · have h1 := plane.injective h
    have h0 : (r : ℂ) * Complex.exp ((Ω * t : ℝ) * Complex.I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
    exact Fin.ext (hξ.pow_inj i.2 j.2 (mul_left_cancel₀ h0 h1))
  all_goals
    have hl : HasDerivAt (fun t : ℝ => ((Ω * t : ℝ) : ℂ) * Complex.I) (Ω * Complex.I) t := by
      have := (((hasDerivAt_id t).const_mul Ω).ofReal_comp).mul_const Complex.I
      simpa using this
    have hρ : HasDerivAt (fun t : ℝ => (r : ℂ) * Complex.exp ((Ω * t : ℝ) * Complex.I)) (Ω * Complex.I * (r * Complex.exp ((Ω * t : ℝ) * Complex.I))) t := (hl.cexp.const_mul (r : ℂ)).congr_deriv (by ring)
  · refine hasDerivWithinAt_pi.2 fun j => ?_
    have h1 : HasDerivAt (plane.toContinuousLinearMap ∘ fun t : ℝ => (r : ℂ) * Complex.exp ((Ω * t : ℝ) * Complex.I) * ξ ^ (j : ℕ)) (plane.toContinuousLinearMap (Ω * Complex.I * (r * Complex.exp ((Ω * t : ℝ) * Complex.I)) * ξ ^ (j : ℕ))) t :=
      plane.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hρ.mul_const (ξ ^ (j : ℕ)))
    exact h1.hasDerivWithinAt
  · refine hasDerivWithinAt_pi.2 fun j => ?_
    have h1 : HasDerivAt (plane.toContinuousLinearMap ∘ fun t : ℝ => Ω * Complex.I * ((r : ℂ) * Complex.exp ((Ω * t : ℝ) * Complex.I)) * ξ ^ (j : ℕ)) (plane.toContinuousLinearMap (Ω * Complex.I * (Ω * Complex.I * (r * Complex.exp ((Ω * t : ℝ) * Complex.I))) * ξ ^ (j : ℕ))) t :=
      plane.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ((hρ.const_mul (Ω * Complex.I)).mul_const (ξ ^ (j : ℕ)))
    refine HasDerivWithinAt.congr_deriv (h1.hasDerivWithinAt (s := Ici 0)) ?_
    show plane _ = accel (fun _ : Fin N => M) (fun i => plane (r * Complex.exp ((Ω * t : ℝ) * Complex.I) * ξ ^ (i : ℕ))) j
    rw [ring_pull hN hξ]
    congr 1
    have hn : ‖(r : ℂ) * Complex.exp ((Ω * t : ℝ) * Complex.I)‖ = r := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
    rw [hn, ← hΩ, mul_div_assoc, div_self (pow_pos hr 3).ne', mul_one]
    push_cast
    linear_combination (Ω ^ 2 * (r * Complex.exp (Ω * t * Complex.I)) * ξ ^ (j : ℕ) : ℂ) * Complex.I_sq

/-- **Every number of equal bodies from three on has a motion under Newton's pull that lasts for ever and sends no quadrupole wave in any direction.** -/
theorem silent_ring (hN : 3 ≤ N) {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    ∃ q v : ℝ → Fin N → E3, (∀ T, IsNBodySolution (fun _ : Fin N => M) T (q 0) (v 0) q v) ∧ (∀ t j, ‖q t j‖ = r) ∧
      ∀ p : Coord 4, space p ≠ 0 → ∀ j k : Fin 3, sourceWave (second Finset.univ (fun _ : Fin N => M) fun i t => q t i) p j.succ k.succ = 0 := by
  have h0 : 0 < N := by omega
  have hξ := Complex.isPrimitiveRoot_exp N h0.ne'
  set ξ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hS := ringSum_pos (N := N) (by omega)
  have hΩ : √(M * ringSum N / r ^ 3) ^ 2 * r ^ 3 = M * ringSum N := by rw [Real.sq_sqrt (by positivity)]; field_simp
  have hρ : ∀ t : ℝ, ‖(r : ℂ) * Complex.exp ((√(M * ringSum N / r ^ 3) * t : ℝ) * Complex.I)‖ = r := fun t => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  refine ⟨corner N ξ r √(M * ringSum N / r ^ 3), cornerVel N ξ r √(M * ringSum N / r ^ 3), ring_moves h0 hξ hr hΩ, fun t j => ?_, fun p hp j k => ?_⟩
  · rw [corner, LinearIsometry.norm_map, norm_mul, hρ, norm_pow, hξ.norm'_eq_one h0.ne', one_pow, mul_one]
  · exact ring_silent hN hξ M (ρ := fun t => r * Complex.exp ((√(M * ringSum N / r ^ 3) * t : ℝ) * Complex.I)) hρ hp j k

end RH.ShrinkingPair.Ring

end

#print axioms RH.ShrinkingPair.Ring.ring_pull
#print axioms RH.ShrinkingPair.Ring.ring_moves
#print axioms RH.ShrinkingPair.Ring.silent_ring
