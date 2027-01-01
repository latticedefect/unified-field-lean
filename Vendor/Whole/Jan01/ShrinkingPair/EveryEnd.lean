import Vendor.Whole.Jan01.ShrinkingPair.Energy
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone

/-!
# The end of a motion: every body has a limiting position, or the bodies fly off to infinity

Tom, 2027-01-01: "wire it all up and prove it". The theorem of Painlevé and von Zeipel for Newton's equations, for any number of bodies of any positive masses, with no hypothesis.

* **`every_end`**: at the end of a finite time either the diameter tends to infinity, or every body has a limiting position. There is nothing else: no oscillation.
* `EveryStart.lean`: if the limits are different places the motion goes on (`extends_past`), so from every state without a collision the motion lasts for ever, or after a finite time two bodies meet, or the bodies fly off to infinity (`every_start`).
* **`no_limit_iff`**, **`bs1B_iff`**: so a singularity that is not a collision, in the sense of Coley's BS1 (B), is a flight to infinity, and nothing else.

**The proof.** By the Lagrange–Jacobi identity (`virial`) and the energy, `(Σ m|q|²)'' = K + U + 3E`. So `Σ m|q|²` is convex up to a parabola: it tends to infinity or stays bounded. If it stays bounded, take a polynomial `P` and one coordinate `x`. The second derivative of `Σ m P(x)` is at most `2A(K + U)`, because the forces between two bodies nearly cancel in it.
So `Σ m P(x)` is a difference of two bounded convex functions and has a limit (`test_sum`). Taking for `P` the polynomial that vanishes at the places of one limit point, every body comes near to those finitely many places, and being continuous it goes to one of them (`settles`).
OpenAI's Theorem 2.1 (§2.1 of "Sharp phase-volume thresholds…") proves more, with a rate `(T − t)^(2/3)`, by a maximum over subsets of the bodies; this argument is a different one.

**Triviality check.** The statement is classical (1897, 1908). It is not in Mathlib.

**Not here.** The rate. Motion after a collision.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair

open Set Filter Topology MeasureTheory RH.ColeyProblems RH.SixBodies Polynomial
open scoped InnerProductSpace

variable {N : ℕ} {m : Fin N → ℝ}

/-! ## 1. A convex function at the end of an interval -/

section convex
variable {T : ℝ} {f f' f'' : ℝ → ℝ}

theorem mono_end {s : ℝ} (hs : 0 ≤ s) (h1 : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (f' t) (Ici 0) t) (h0 : ∀ t ∈ Ico s T, 0 ≤ f' t) : MonotoneOn f (Ico s T) := by
  have hI : Ico s T ⊆ Ico 0 T := Ico_subset_Ico_left hs
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ico s T) (fun t ht => (h1 t (hI ht)).continuousWithinAt.mono fun x hx => hs.trans hx.1) (fun t ht => ?_) fun t ht => h0 t (interior_subset ht)
  exact (h1 t (hI (interior_subset ht))).mono fun x hx => hs.trans (interior_subset hx).1

theorem convex_end (h1 : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (f' t) (Ici 0) t) (h2 : ∀ t ∈ Ico 0 T, HasDerivWithinAt f' (f'' t) (Ici 0) t) (h3 : ∀ t ∈ Ico 0 T, 0 ≤ f'' t) :
    (∃ s ∈ Ico 0 T, MonotoneOn f (Ico s T)) ∨ AntitoneOn f (Ico 0 T) := by
  have hm := mono_end le_rfl h2 h3
  by_cases h : ∃ s ∈ Ico 0 T, 0 ≤ f' s
  · obtain ⟨s, hs, h0⟩ := h
    exact Or.inl ⟨s, hs, mono_end hs.1 h1 fun t ht => h0.trans (hm hs ⟨hs.1.trans ht.1, ht.2⟩ ht.1)⟩
  · push Not at h
    refine Or.inr ?_
    have := mono_end (f := fun t => -f t) (f' := fun t => -f' t) le_rfl (fun t ht => (h1 t ht).neg) fun t ht => (neg_pos.2 (h t ht)).le
    exact fun x hx y hy hxy => neg_le_neg_iff.1 (this hx hy hxy)

/-- A bounded convex function has a limit. -/
theorem convex_limit (h1 : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (f' t) (Ici 0) t) (h2 : ∀ t ∈ Ico 0 T, HasDerivWithinAt f' (f'' t) (Ici 0) t) (h3 : ∀ t ∈ Ico 0 T, 0 ≤ f'' t) (hT : 0 < T)
    {C : ℝ} (hC : ∀ t ∈ Ico 0 T, |f t| ≤ C) : ∃ L, Tendsto f (𝓝[<] T) (𝓝 L) := by
  rcases convex_end h1 h2 h3 with ⟨s, hs, hm⟩ | ha
  · refine ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 hs.2) (hm.mono Ioo_subset_Ico_self) ⟨C, ?_⟩⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (abs_le.1 (hC t ⟨hs.1.trans ht.1.le, ht.2⟩)).2
  · refine ⟨_, AntitoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 hT) (ha.mono Ioo_subset_Ico_self) ⟨-C, ?_⟩⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (abs_le.1 (hC t ⟨ht.1.le, ht.2⟩)).1

/-- A convex function tends to infinity or is bounded above. -/
theorem convex_or (h1 : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (f' t) (Ici 0) t) (h2 : ∀ t ∈ Ico 0 T, HasDerivWithinAt f' (f'' t) (Ici 0) t) (h3 : ∀ t ∈ Ico 0 T, 0 ≤ f'' t) (hT : 0 < T) :
    Tendsto f (𝓝[<] T) atTop ∨ ∃ C, ∀ t ∈ Ico 0 T, f t ≤ C := by
  rcases convex_end h1 h2 h3 with ⟨s, hs, hm⟩ | ha
  · by_cases hb : ∃ C, ∀ t ∈ Ico s T, f t ≤ C
    · obtain ⟨C, hC⟩ := hb
      have hc : ContinuousOn f (Icc 0 s) := fun t ht => (h1 t ⟨ht.1, ht.2.trans_lt hs.2⟩).continuousWithinAt.mono Icc_subset_Ici_self
      obtain ⟨C', hC'⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
      refine Or.inr ⟨max C C', fun t ht => ?_⟩
      rcases le_total t s with h | h
      · exact (hC' ⟨t, ⟨ht.1, h⟩, rfl⟩).trans (le_max_right _ _)
      · exact (hC t ⟨h, ht.2⟩).trans (le_max_left _ _)
    · push Not at hb
      refine Or.inl (tendsto_atTop.2 fun C => ?_)
      obtain ⟨t₁, ht₁, h⟩ := hb C
      filter_upwards [Ico_mem_nhdsLT ht₁.2] with t ht
      exact h.le.trans (hm ht₁ ⟨ht₁.1.trans ht.1, ht.2⟩ ht.1)
  · exact Or.inr ⟨f 0, fun t ht => ha ⟨le_rfl, hT⟩ ht ht.1⟩

end convex

/-! ## 2. The centre of mass -/

theorem sum_accel (m : Fin N → ℝ) (x : Fin N → E3) : ∑ i, m i • accel m x i = 0 := by
  let g : Fin N → Fin N → E3 := fun i j => if j = i then 0 else (m i * m j * ‖x j - x i‖⁻¹ ^ 3) • (x j - x i)
  have e : ∑ i, m i • accel m x i = ∑ i, ∑ j, g i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold accel
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [g]
    split_ifs
    · simp
    · rw [smul_smul]; congr 1; ring
  have h1 : ∀ i j, g j i = -g i j := fun i j => by
    simp only [g]
    by_cases h : j = i
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), norm_sub_rev, ← smul_neg, neg_sub]; congr 1; ring
  have h2 : ∑ i, ∑ j, g i j = -∑ i, ∑ j, g i j := by
    calc ∑ i, ∑ j, g i j = ∑ i, ∑ j, g j i := Finset.sum_comm
      _ = ∑ i, ∑ j, -g i j := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j
      _ = _ := by simp only [Finset.sum_neg_distrib]
  have h3 : (2 : ℝ) • ∑ i, ∑ j, g i j = 0 := by rw [two_smul]; nth_rewrite 1 [h2]; exact neg_add_cancel _
  rw [e]
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

/-- The centre of mass moves in a straight line, so it stays bounded in a finite time. -/
theorem centre_bounded {T : ℝ} {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : IsNBodySolution m T x₀ v₀ q v) : ∃ B, ∀ t ∈ Ico 0 T, ‖∑ i, m i • q t i‖ ≤ B := by
  have h1 : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => ∑ i, m i • q t i) (∑ i, m i • v t i) (Ici 0) t := fun t ht =>
    HasDerivWithinAt.fun_sum fun i _ => (hasDerivWithinAt_pi.1 (h.2.2 t ht).2.1 i).const_smul (m i)
  have h2 : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => ∑ i, m i • v t i) 0 (Ici 0) t := fun t ht => by
    have := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => (hasDerivWithinAt_pi.1 (h.2.2 t ht).2.2 i).const_smul (m i)
    rwa [sum_accel] at this
  have h3 : ∀ t ∈ Ico 0 T, ∑ i, m i • v t i = ∑ i, m i • v 0 i := fun t ht =>
    constant_of_has_deriv_right_zero (fun s hs => (h2 s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousWithinAt.mono Icc_subset_Ici_self) (fun s hs => (h2 s ⟨hs.1, hs.2.trans ht.2⟩).mono (Ici_subset_Ici.2 hs.1)) t (right_mem_Icc.2 ht.1)
  refine ⟨‖∑ i, m i • q 0 i‖ + ‖∑ i, m i • v 0 i‖ * T, fun t ht => ?_⟩
  have h4 := norm_image_sub_le_of_norm_deriv_right_le_segment (f := fun t => ∑ i, m i • q t i) (f' := fun t => ∑ i, m i • v t i) (a := 0) (b := t) (C := ‖∑ i, m i • v 0 i‖)
    (fun s hs => (h1 s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousWithinAt.mono Icc_subset_Ici_self) (fun s hs => (h1 s ⟨hs.1, hs.2.trans ht.2⟩).mono (Ici_subset_Ici.2 hs.1)) (fun s hs => (congrArg norm (h3 s ⟨hs.1, hs.2.trans ht.2⟩)).le) t (right_mem_Icc.2 ht.1)
  have h5 : ‖∑ i, m i • v 0 i‖ * (t - 0) ≤ ‖∑ i, m i • v 0 i‖ * T := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (norm_nonneg _)
  have h6 := norm_le_norm_add_norm_sub' (∑ i, m i • q t i) (∑ i, m i • q 0 i)
  linarith

theorem norm_le_centre (hm : ∀ i, 0 < m i) (x : Fin N → E3) (i : Fin N) : (∑ j, m j) * ‖x i‖ ≤ ‖∑ j, m j • x j‖ + (∑ j, m j) * Metric.diam (range x) := by
  have hM : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => (hm j).le
  have e : (∑ j, m j) • x i = ∑ j, m j • x j + ∑ j, m j • (x i - x j) := by
    rw [← Finset.sum_add_distrib, Finset.sum_smul]; exact Finset.sum_congr rfl fun j _ => by rw [smul_sub]; abel
  have h1 : ‖∑ j, m j • (x i - x j)‖ ≤ (∑ j, m j) * Metric.diam (range x) := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_smul, Real.norm_of_nonneg (hm j).le, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem (finite_range x).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩) (hm j).le
  calc (∑ j, m j) * ‖x i‖ = ‖(∑ j, m j) • x i‖ := by rw [norm_smul, Real.norm_of_nonneg hM]
    _ ≤ _ := by rw [e]; exact (norm_add_le _ _).trans (by linarith)

/-! ## 3. To infinity, or bounded -/

theorem kin_nonneg (hm : ∀ i, 0 < m i) (v : Fin N → E3) : 0 ≤ kin m v := div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hm i).le (sq_nonneg _)) two_pos.le

theorem pull_nonneg (hm : ∀ i, 0 < m i) (x : Fin N → E3) : 0 ≤ pull m x :=
  div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by have := mul_pos (hm i) (hm j); split_ifs <;> positivity) two_pos.le

theorem hasDeriv_sq (c t : ℝ) : HasDerivWithinAt (fun t : ℝ => c * t ^ 2) (c * (2 * t)) (Ici 0) t ∧ HasDerivWithinAt (fun t : ℝ => c * (2 * t)) (c * 2) (Ici 0) t :=
  ⟨by simpa using ((hasDerivAt_pow 2 t).const_mul c).hasDerivWithinAt, by simpa using (((hasDerivAt_id t).const_mul 2).const_mul c).hasDerivWithinAt⟩

theorem flies_or_bounded (hm : ∀ i, 0 < m i) {T : ℝ} (hT : 0 < T) {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : IsNBodySolution m T x₀ v₀ q v) :
    FliesOff m T x₀ v₀ q v ∨ ∃ R, ∀ t ∈ Ico 0 T, ∀ i, ‖q t i‖ ≤ R := by
  set E := energy m x₀ v₀
  have hM : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => (hm j).le
  have key := convex_or (f := fun t => (∑ i, m i * ‖q t i‖ ^ 2) + |E| * t ^ 2) (f' := fun t => (∑ i, m i * (2 * ⟪q t i, v t i⟫_ℝ)) + |E| * (2 * t)) (f'' := fun t => (4 * kin m (v t) - 2 * pull m (q t)) + |E| * 2)
    (fun t ht => (virial h ht).1.add (hasDeriv_sq |E| t).1) (fun t ht => (virial h ht).2.add (hasDeriv_sq |E| t).2) (fun t ht => by
      have h1 := energy_conserved h ht
      have h2 := kin_nonneg hm (v t)
      have h3 := neg_abs_le E
      unfold energy at h1
      simp only [E, energy] at h3 ⊢
      linarith) hT
  rcases key with h1 | ⟨C, hC⟩
  · refine Or.inl ⟨h, tendsto_atTop.2 fun D => ?_⟩
    obtain ⟨B, hB⟩ := centre_bounded h
    filter_upwards [h1.eventually_gt_atTop (invMass m * (B + (∑ j, m j) * |D|) ^ 2 * (∑ j, m j) * invMass m + |E| * T ^ 2), Ico_mem_nhdsLT hT] with t h2 ht
    by_contra hc
    push Not at hc
    have hd : Metric.diam (range (q t)) ≤ |D| := hc.le.trans (le_abs_self D)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB t ht)
    have h3 : ∀ i, ‖q t i‖ ≤ invMass m * (B + (∑ j, m j) * |D|) := fun i => by
      have h4 := (norm_le_centre hm (q t) i).trans (add_le_add (hB t ht) (mul_le_mul_of_nonneg_left hd hM))
      have h5 : m i * ‖q t i‖ ≤ (∑ j, m j) * ‖q t i‖ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => (hm j).le) (Finset.mem_univ i)) (norm_nonneg _)
      calc ‖q t i‖ = (m i)⁻¹ * (m i * ‖q t i‖) := by rw [← mul_assoc, inv_mul_cancel₀ (hm i).ne', one_mul]
        _ ≤ invMass m * (B + (∑ j, m j) * |D|) := mul_le_mul (inv_le_invMass hm i) (h5.trans h4) (mul_nonneg (hm i).le (norm_nonneg _)) (invMass_nonneg hm)
    have h6 : ∑ i, m i * ‖q t i‖ ^ 2 ≤ (∑ j, m j) * (invMass m * (B + (∑ j, m j) * |D|)) ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h3 i) 2) (hm i).le
    have h7 : |E| * t ^ 2 ≤ |E| * T ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2.le 2) (abs_nonneg _)
    have e : invMass m * (B + (∑ j, m j) * |D|) ^ 2 * (∑ j, m j) * invMass m = (∑ j, m j) * (invMass m * (B + (∑ j, m j) * |D|)) ^ 2 := by ring
    linarith
  · refine Or.inr ⟨√(invMass m * C), fun t ht i => Real.le_sqrt_of_sq_le ?_⟩
    have h1 : m i * ‖q t i‖ ^ 2 ≤ C := by
      have h2 := Finset.single_le_sum (f := fun i => m i * ‖q t i‖ ^ 2) (fun j _ => mul_nonneg (hm j).le (sq_nonneg _)) (Finset.mem_univ i)
      have h3 : (∑ i, m i * ‖q t i‖ ^ 2) + |E| * t ^ 2 ≤ C := hC t ht
      have h4 : 0 ≤ |E| * t ^ 2 := by positivity
      linarith
    calc ‖q t i‖ ^ 2 = (m i)⁻¹ * (m i * ‖q t i‖ ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ (hm i).ne', one_mul]
      _ ≤ invMass m * C := mul_le_mul (inv_le_invMass hm i) h1 (mul_nonneg (hm i).le (sq_nonneg _)) (invMass_nonneg hm)

/-! ## 4. Test sums -/

theorem coord_deriv {w : ℝ → Fin N → E3} {w' : Fin N → E3} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt w w' s t) (i : Fin N) (k : Fin 3) : HasDerivWithinAt (fun t => w t i k) (w' i k) s t :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_pi.1 h i)

theorem coord_le (x : E3) (k : Fin 3) : |x k| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x k

/-- In a test sum the forces between two bodies nearly cancel. -/
theorem force_le (hm : ∀ i, 0 < m i) {x : Fin N → E3} (hne : ∀ i j, i ≠ j → x i ≠ x j) {g : ℝ → ℝ} {A : ℝ} (hA' : 0 ≤ A) (k : Fin 3) (hg : ∀ i j, |g (x i k) - g (x j k)| ≤ A * |x i k - x j k|) :
    |∑ i, m i * (g (x i k) * accel m x i k)| ≤ A * pull m x := by
  let G : Fin N → Fin N → ℝ := fun i j => if j = i then 0 else m i * m j * ‖x j - x i‖⁻¹ ^ 3 * (g (x i k) * (x j k - x i k))
  have e1 : ∑ i, m i * (g (x i k) * accel m x i k) = ∑ i, ∑ j, G i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have : accel m x i k = ∑ j, if j = i then 0 else m j * ‖x j - x i‖⁻¹ ^ 3 * (x j k - x i k) := by
      have h := map_sum (EuclideanSpace.proj (𝕜 := ℝ) k : E3 →L[ℝ] ℝ) (fun j => if j = i then (0 : E3) else (m j * ‖x j - x i‖⁻¹ ^ 3) • (x j - x i)) Finset.univ
      refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
      split_ifs <;> simp
    rw [this, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [G]; split_ifs <;> ring
  have e2 := sum_pairs G
  have h1 : ∀ i j, |G i j + G j i| ≤ A * if j = i then 0 else m i * m j * ‖x j - x i‖⁻¹ := fun i j => by
    by_cases hj : j = i
    · subst hj; simp [G]
    · have hp := mul_pos (hm i) (hm j)
      have hn : 0 < ‖x j - x i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne j i hj))
      have e3 : G i j + G j i = m i * m j * ‖x j - x i‖⁻¹ ^ 3 * (-(g (x i k) - g (x j k)) * (x i k - x j k)) := by
        simp only [G, hj, Ne.symm hj, if_false]; rw [norm_sub_rev (x i) (x j)]; ring
      have h2 : |x i k - x j k| ≤ ‖x j - x i‖ := by rw [norm_sub_rev]; exact coord_le (x i - x j) k
      have h3 : |-(g (x i k) - g (x j k)) * (x i k - x j k)| ≤ A * ‖x j - x i‖ ^ 2 := by
        rw [abs_mul, abs_neg]
        calc _ ≤ A * |x i k - x j k| * |x i k - x j k| := mul_le_mul_of_nonneg_right (hg i j) (abs_nonneg _)
          _ = A * |x i k - x j k| ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h2 2) hA'
      rw [e3, abs_mul, abs_of_nonneg (by positivity), if_neg hj]
      calc _ ≤ m i * m j * ‖x j - x i‖⁻¹ ^ 3 * (A * ‖x j - x i‖ ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by field_simp
  have h2 : |∑ i, ∑ j, (G i j + G j i)| ≤ ∑ i, ∑ j, A * if j = i then 0 else m i * m j * ‖x j - x i‖⁻¹ :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h1 i j))
  have e3 : ∑ i, ∑ j, (A * if j = i then 0 else m i * m j * ‖x j - x i‖⁻¹) = 2 * (A * pull m x) := by
    simp only [← Finset.mul_sum]; unfold pull; ring
  rw [e1]
  rw [e2, e3, abs_mul, abs_two] at h2
  linarith

/-- **A test sum has a limit** while the bodies stay bounded. -/
theorem test_sum (hm : ∀ i, 0 < m i) {T : ℝ} (hT : 0 < T) {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : IsNBodySolution m T x₀ v₀ q v) {R : ℝ} (hR : ∀ t ∈ Ico 0 T, ∀ i, ‖q t i‖ ≤ R) (P : ℝ[X]) (k : Fin 3) :
    ∃ L, Tendsto (fun t => ∑ i, m i * P.eval (q t i k)) (𝓝[<] T) (𝓝 L) := by
  set E := energy m x₀ v₀
  set M := ∑ j, m j
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => (hm j).le
  have hx : ∀ t ∈ Ico 0 T, ∀ i, q t i k ∈ Icc (-R) R := fun t ht i => abs_le.1 ((coord_le _ k).trans (hR t ht i))
  obtain ⟨A₀, hA₀⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn (f := fun y => P.eval y) P.continuous.continuousOn
  obtain ⟨A₂, hA₂⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn (f := fun y => P.derivative.derivative.eval y) P.derivative.derivative.continuous.continuousOn
  set A := max A₂ 0
  have hA : 0 ≤ A := le_max_right _ _
  have hA2 : ∀ y ∈ Icc (-R) R, ‖P.derivative.derivative.eval y‖ ≤ A := fun y hy => (hA₂ y hy).trans (le_max_left _ _)
  have hlip : ∀ y ∈ Icc (-R) R, ∀ z ∈ Icc (-R) R, |P.derivative.eval y - P.derivative.eval z| ≤ A * |y - z| := fun y hy z hz =>
    (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y => P.derivative.eval y) (fun w _ => (P.derivative.hasDerivAt w).hasDerivWithinAt) hA2 hz hy
  have d1 : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => ∑ i, m i * P.eval (q t i k)) (∑ i, m i * (P.derivative.eval (q t i k) * v t i k)) (Ici 0) t := fun t ht =>
    HasDerivWithinAt.fun_sum fun i _ => ((P.hasDerivAt _).comp_hasDerivWithinAt t (coord_deriv (h.2.2 t ht).2.1 i k)).const_mul (m i)
  have d2 : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => ∑ i, m i * (P.derivative.eval (q t i k) * v t i k))
      (∑ i, m i * (P.derivative.derivative.eval (q t i k) * v t i k * v t i k + P.derivative.eval (q t i k) * accel m (q t) i k)) (Ici 0) t := fun t ht =>
    HasDerivWithinAt.fun_sum fun i _ => (((P.derivative.hasDerivAt _).comp_hasDerivWithinAt t (coord_deriv (h.2.2 t ht).2.1 i k)).mul (coord_deriv (h.2.2 t ht).2.2 i k)).const_mul (m i)
  have b2 : ∀ t ∈ Ico 0 T, |∑ i, m i * (P.derivative.derivative.eval (q t i k) * v t i k * v t i k + P.derivative.eval (q t i k) * accel m (q t) i k)| ≤ 2 * A * kin m (v t) + A * pull m (q t) := fun t ht => by
    have e : ∑ i, m i * (P.derivative.derivative.eval (q t i k) * v t i k * v t i k + P.derivative.eval (q t i k) * accel m (q t) i k)
        = ∑ i, m i * (P.derivative.derivative.eval (q t i k) * v t i k * v t i k) + ∑ i, m i * (P.derivative.eval (q t i k) * accel m (q t) i k) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ (force_le (g := fun y => P.derivative.eval y) hm (h.2.2 t ht).1 hA k fun i j => hlip _ (hx t ht i) _ (hx t ht j)))
    have e2 : 2 * A * kin m (v t) = ∑ i, m i * (A * ‖v t i‖ ^ 2) := by
      unfold kin; rw [show 2 * A * ((∑ i, m i * ‖v t i‖ ^ 2) / 2) = A * ∑ i, m i * ‖v t i‖ ^ 2 by ring, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_pos (hm i), abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hm i).le
    calc _ ≤ A * |v t i k| * |v t i k| := by gcongr; exact hA2 _ (hx t ht i)
      _ = A * |v t i k| ^ 2 := by ring
      _ ≤ _ := by gcongr; exact coord_le _ k
  let I : ℝ → ℝ := fun t => ∑ i, m i * ‖q t i‖ ^ 2
  let G : ℝ → ℝ := fun t => 2 * A * I t + (-(3 * A * E)) * t ^ 2
  have g1 : ∀ t ∈ Ico 0 T, HasDerivWithinAt G (2 * A * (∑ i, m i * (2 * ⟪q t i, v t i⟫_ℝ)) + (-(3 * A * E)) * (2 * t)) (Ici 0) t := fun t ht => ((virial h ht).1.const_mul _).add (hasDeriv_sq _ t).1
  have g2 : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => 2 * A * (∑ i, m i * (2 * ⟪q t i, v t i⟫_ℝ)) + (-(3 * A * E)) * (2 * t)) (2 * A * (kin m (v t) + pull m (q t))) (Ici 0) t := fun t ht => by
    refine (((virial h ht).2.const_mul _).add (hasDeriv_sq _ t).2).congr_deriv ?_
    have h1 := energy_conserved h ht
    have h2 : E = kin m (v t) - pull m (q t) := h1.symm
    rw [h2]; ring
  have bI : ∀ t ∈ Ico 0 T, |G t| ≤ 2 * A * (M * R ^ 2) + |3 * A * E| * T ^ 2 := fun t ht => by
    have h1 : 0 ≤ I t := Finset.sum_nonneg fun i _ => mul_nonneg (hm i).le (sq_nonneg _)
    have h2 : I t ≤ M * R ^ 2 := by
      simp only [I, M]; rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hR t ht i) 2) (hm i).le
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (by positivity)]; gcongr
    · rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg t)]; gcongr; exacts [ht.1, ht.2.le]
  have bJ : ∀ t ∈ Ico 0 T, |∑ i, m i * P.eval (q t i k)| ≤ M * A₀ := fun t ht => by
    simp only [M]; rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_pos (hm i)]
    exact mul_le_mul_of_nonneg_left (hA₀ _ (hx t ht i)) (hm i).le
  obtain ⟨L₁, hL₁⟩ := convex_limit g1 g2 (fun t ht => mul_nonneg (by positivity) (add_nonneg (kin_nonneg hm _) (pull_nonneg hm _))) hT bI
  obtain ⟨L₂, hL₂⟩ := convex_limit (fun t ht => (g1 t ht).add (d1 t ht)) (fun t ht => (g2 t ht).add (d2 t ht)) (fun t ht => by
    have h1 := (abs_le.1 (b2 t ht)).1
    have h2 := mul_nonneg hA (pull_nonneg hm (q t))
    linarith) hT (fun t ht => (abs_add_le _ _).trans (add_le_add (bI t ht) (bJ t ht)))
  refine ⟨L₂ - L₁, (hL₂.sub hL₁).congr fun t => ?_⟩
  simp

/-! ## 5. Every body settles -/

/-- A bounded continuous function along which a polynomial tends to zero has a limit. -/
theorem settles {T R : ℝ} (hT : 0 < T) {x : ℝ → ℝ} (hc : ContinuousOn x (Ico 0 T)) (hb : ∀ t ∈ Ico 0 T, |x t| ≤ R) {P : ℝ[X]} (hP0 : P ≠ 0) (hP : Tendsto (fun t => P.eval (x t)) (𝓝[<] T) (𝓝 0)) :
    ∃ c, Tendsto x (𝓝[<] T) (𝓝 c) := by
  have hev : ∀ᶠ t in 𝓝[<] T, |x t| ≤ R := by filter_upwards [Ico_mem_nhdsLT hT] with t ht using hb t ht
  refine tendsto_of_no_upcrossings dense_univ (fun a _ b _ hab ⟨h1, h2⟩ => ?_) ⟨R, hev.mono fun t ht => (abs_le.1 ht).2⟩ ⟨-R, hev.mono fun t ht => (abs_le.1 ht).1⟩
  obtain ⟨c, hcI, hcr⟩ := (Ioo_infinite hab).exists_notMem_finset P.roots.toFinset
  have hne : P.eval c ≠ 0 := fun h => hcr (by rw [Multiset.mem_toFinset, mem_roots hP0]; exact h)
  have h3 : ∀ᶠ t in 𝓝[<] T, P.eval (x t) ≠ P.eval c := hP.eventually_ne hne.symm
  obtain ⟨s, hs, hsub⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hT).1 h3
  obtain ⟨t₁, h4, ht₁⟩ := (h1.and_eventually (Ioo_mem_nhdsLT hs.2)).exists
  obtain ⟨t₂, h5, ht₂⟩ := (h2.and_eventually (Ioo_mem_nhdsLT hs.2)).exists
  obtain ⟨t, ht, hte⟩ := isPreconnected_Ioo.intermediate_value ht₁ ht₂ (hc.mono fun y hy => ⟨hs.1.trans hy.1.le, hy.2⟩) ⟨(h4.trans hcI.1).le, (hcI.2.trans h5).le⟩
  exact hsub ht (by rw [hte])

/-- **Painlevé and von Zeipel**: at the end of a finite time the bodies fly off to infinity, or every one has a limiting position. -/
theorem every_end (hm : ∀ i, 0 < m i) {T : ℝ} (hT : 0 < T) {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : IsNBodySolution m T x₀ v₀ q v) :
    FliesOff m T x₀ v₀ q v ∨ ∃ L, Tendsto q (𝓝[<] T) (𝓝 L) := by
  refine (flies_or_bounded hm hT h).imp id fun ⟨R, hR⟩ => ?_
  have hqc : ∀ i k, ContinuousOn (fun t => q t i k) (Ico 0 T) := fun i k t ht => (coord_deriv (h.2.2 t ht).2.1 i k).continuousWithinAt.mono fun y hy => hy.1
  have key : ∀ i k, ∃ c, Tendsto (fun t => q t i k) (𝓝[<] T) (𝓝 c) := fun i k => by
    have hK : IsCompact (univ.pi fun _ : Fin N => Icc (-R) R) := isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨y, _, hy⟩ := hK.exists_mapClusterPt (f := 𝓝[<] T) (u := fun t i => q t i k) (by
      rw [le_principal_iff, mem_map]
      filter_upwards [Ico_mem_nhdsLT hT] with t ht i _
      exact abs_le.1 ((coord_le _ k).trans (hR t ht i)))
    let P : ℝ[X] := ∏ j, (X - C (y j)) ^ 2
    have hP0 : P ≠ 0 := (monic_prod_of_monic _ _ fun j _ => (monic_X_sub_C (y j)).pow 2).ne_zero
    have hPn : ∀ r, 0 ≤ P.eval r := fun r => by simp only [P, eval_prod, eval_pow]; exact Finset.prod_nonneg fun j _ => sq_nonneg _
    have hPz : ∀ j, P.eval (y j) = 0 := fun j => by simp only [P, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    obtain ⟨L, hL⟩ := test_sum hm hT h hR P k
    have hF : Continuous fun z : Fin N → ℝ => ∑ j, m j * P.eval (z j) := continuous_finsetSum _ fun j _ => continuous_const.mul (P.continuous.comp (continuous_apply j))
    have h1 := hy.continuousAt_comp (f := fun z : Fin N → ℝ => ∑ j, m j * P.eval (z j)) hF.continuousAt
    have h2 : (∑ j, m j * P.eval (y j)) = L := by
      have h3 : (𝓝 (∑ j, m j * P.eval (y j)) ⊓ 𝓝 L).NeBot := h1.neBot.mono (inf_le_inf_left _ hL)
      exact eq_of_nhds_neBot h3
    have h0 : L = 0 := by rw [← h2]; exact Finset.sum_eq_zero fun j _ => by rw [hPz, mul_zero]
    rw [h0] at hL
    refine settles hT (hqc i k) (fun t ht => (coord_le _ k).trans (hR t ht i)) hP0 ?_
    have h4 : Tendsto (fun t => (m i)⁻¹ * ∑ j, m j * P.eval (q t j k)) (𝓝[<] T) (𝓝 0) := by simpa using hL.const_mul (m i)⁻¹
    refine squeeze_zero (fun t => hPn _) (fun t => ?_) h4
    have h5 := Finset.single_le_sum (f := fun j => m j * P.eval (q t j k)) (fun j _ => mul_nonneg (hm j).le (hPn _)) (Finset.mem_univ i)
    calc P.eval (q t i k) = (m i)⁻¹ * (m i * P.eval (q t i k)) := by rw [← mul_assoc, inv_mul_cancel₀ (hm i).ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (inv_pos.2 (hm i)).le
  choose c hc using key
  refine ⟨fun i => WithLp.toLp 2 (c i), tendsto_pi_nhds.2 fun i => ?_⟩
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).tendsto (c i)).comp (tendsto_pi_nhds.2 fun k => hc i k)

/-- **A singularity at which the positions have no limit is a flight to infinity.** -/
theorem no_limit_iff (hm : ∀ i, 0 < m i) {T : ℝ} (hT : 0 < T) {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : IsNBodySolution m T x₀ v₀ q v) :
    (¬ ∃ L, Tendsto q (𝓝[<] T) (𝓝 L)) ↔ FliesOff m T x₀ v₀ q v :=
  ⟨fun hn => (every_end hm hT h).resolve_right hn, fun hf => no_limit hf.2⟩

/-- **Coley's BS1 (B) asks for a flight to infinity, and for nothing else.** -/
theorem bs1B_iff : BS1B ↔ ∃ (N : ℕ) (m : Fin N → ℝ) (T : ℝ) (x₀ v₀ : Fin N → E3) (q v : ℝ → Fin N → E3), (∀ i, 0 < m i) ∧ 0 < T ∧ FliesOff m T x₀ v₀ q v :=
  ⟨fun ⟨N, m, T, x₀, v₀, q, v, hm, hT, h, hn⟩ => ⟨N, m, T, x₀, v₀, q, v, hm, hT, (no_limit_iff hm hT h).1 hn⟩, fun ⟨N, m, T, x₀, v₀, q, v, hm, hT, h⟩ => ⟨N, m, T, x₀, v₀, q, v, hm, hT, h.1, (no_limit_iff hm hT h.1).2 h⟩⟩

end RH.ShrinkingPair

end

#print axioms RH.ShrinkingPair.every_end
#print axioms RH.ShrinkingPair.no_limit_iff
#print axioms RH.ShrinkingPair.bs1B_iff
