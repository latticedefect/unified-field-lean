import Vendor.Whole.Jan02.DiracBelt.Belt
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# There are two kinds of closed ways of turning, and no more

`belt_iff` is about turns round one axis. Here every closed way of turning a body, about axes that change as they like.

* **`spin_loop_undone`**, `SU2` is simply connected: every closed way in the spin matrices can be undone. They are the sphere of three dimensions. A closed way on it is moved a little into one given by polynomials; that one sweeps out, from the centre, a surface of two dimensions in four; so
  some direction is missed, and the way is drawn together to the point there.
* **`two_kinds`**: every closed way of turning can be moved into the belt without a turn or into the belt with one full turn, and into one of the two only.
* **`no_third`**: so a phase that turning picks up is `1` or `−1`, and never a third of a turn, for a body without a symmetry.
* **`two_loops`**: the group of closed ways of turning, `π₁(SO(3))`, has two elements. His document (§3.0.7): "There are exactly TWO topologically distinct classes of rotation paths".

**What it teaches.** The spinor's sign is all there is to know of a closed way of turning. Nothing else is kept, so nothing finer than `−1` can come from turning a body that has no symmetry of its own. With one it can: a body that looks the same after a third of a turn gives sixths (`Body.lean`, `Bodies.lean`).

**Triviality check.** Classical. Mathlib does not have that a sphere is simply connected, nor `π₁(SO(3))`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracBelt

open Matrix Real Polynomial
open scoped unitInterval

/-! ## 1. The sphere of spin matrices -/

/-- The four coordinates. -/
def coord (A : SU2) : Fin 4 → ℝ := ![(A.1 0 0).re, (A.1 0 0).im, (A.1 0 1).re, (A.1 0 1).im]

theorem coord_unit (A : SU2) : ∑ i, coord A i ^ 2 = 1 := by simpa [Fin.sum_univ_four, coord] using su2_unit A

theorem continuous_coord : Continuous coord := by
  have h0 : Continuous fun A : SU2 => A.1 0 0 := (continuous_apply_apply 0 0).comp continuous_subtype_val
  have h1 : Continuous fun A : SU2 => A.1 0 1 := (continuous_apply_apply 0 1).comp continuous_subtype_val
  refine continuous_pi fun i => ?_
  fin_cases i
  exacts [Complex.continuous_re.comp h0, Complex.continuous_im.comp h0, Complex.continuous_re.comp h1, Complex.continuous_im.comp h1]

theorem len_pos {x : Fin 4 → ℝ} (h : x ≠ 0) : 0 < ∑ i, x i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by have : x i ≠ 0 := hi; positivity⟩

/-- The spin matrix in the direction of four numbers that are not all nought. -/
def dir (x : Fin 4 → ℝ) (h : x ≠ 0) : SU2 :=
  suOf (x 0 / √(∑ i, x i ^ 2)) (x 1 / √(∑ i, x i ^ 2)) (x 2 / √(∑ i, x i ^ 2)) (x 3 / √(∑ i, x i ^ 2)) (by
    have p := len_pos h
    simp only [div_pow, sq_sqrt p.le]
    rw [← add_div, ← add_div, ← add_div, div_eq_one_iff_eq p.ne', Fin.sum_univ_four])

theorem dir_coord (A : SU2) (h : coord A ≠ 0) : dir (coord A) h = A := by
  have e := coord_unit A
  refine Eq.trans ?_ (suOf_eq A)
  simp only [dir, e, sqrt_one, div_one]; rfl

theorem dir_congr {x y : Fin 4 → ℝ} (e : x = y) (h : x ≠ 0) : dir x h = dir y (e ▸ h) := by subst e; rfl

theorem continuous_dir {X : Type*} [TopologicalSpace X] {f : X → Fin 4 → ℝ} (hf : Continuous f) (h : ∀ x, f x ≠ 0) : Continuous fun x => dir (f x) (h x) := by
  have c : ∀ i, Continuous fun x => f x i := fun i => (continuous_apply i).comp hf
  have s : Continuous fun x => √(∑ i, f x i ^ 2) := (continuous_finsetSum _ fun i _ => (c i).pow 2).sqrt
  have n : ∀ x, √(∑ i, f x i ^ 2) ≠ 0 := fun x => (sqrt_pos.2 (len_pos (h x))).ne'
  exact continuous_suOf ((c 0).div s n) ((c 1).div s n) ((c 2).div s n) ((c 3).div s n) _

theorem coord_ne (A : SU2) : coord A ≠ 0 := fun h => by have := coord_unit A; simp [h] at this

/-! ## 2. Every closed way there can be undone -/

/-- A way given by polynomials that is near a given closed one and has its ends. -/
theorem smooth_near (c : I → Fin 4 → ℝ) (hc : Continuous c) : ∃ P : ℝ → Fin 4 → ℝ, ContDiff ℝ 1 P ∧ P 0 = c 0 ∧ P 1 = c 1 ∧ ∀ t : I, ∀ i, |P t i - c t i| ≤ 1 / 4 := by
  have h : ∀ i, ∃ p : ℝ[X], ∀ t : I, |p.eval (t : ℝ) - c t i| < 1 / 8 := fun i => by
    obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 ⟨fun t => c t i, (continuous_apply i).comp hc⟩ (1 / 8) (by norm_num)
    refine ⟨p, fun t => lt_of_le_of_lt ?_ hp⟩
    exact ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn (Set.Icc 0 1) - ⟨fun t => c t i, (continuous_apply i).comp hc⟩) t
  choose p hp using h
  refine ⟨fun x i => (p i).eval x + (c 0 i - (p i).eval 0) * (1 - x) + (c 1 i - (p i).eval 1) * x, ?_, ?_, ?_, fun t i => ?_⟩
  · refine contDiff_pi.2 fun i => ?_
    have : ContDiff ℝ 1 fun x : ℝ => (p i).eval x := by simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using (p i).contDiff_aeval (𝕜 := ℝ) 1
    fun_prop
  · funext i; simp
  · funext i; simp
  · have a := abs_lt.1 (hp i t)
    have b := abs_lt.1 (by simpa using hp i 0)
    have d := abs_lt.1 (by simpa using hp i 1)
    have t0 := t.2.1
    have t1 := t.2.2
    rw [abs_le]; constructor <;> nlinarith

/-- A direction that a way given by smooth functions misses, both ways along it. -/
theorem missed {P : ℝ → Fin 4 → ℝ} (hP : ContDiff ℝ 1 P) : ∃ v : Fin 4 → ℝ, ∀ r x : ℝ, v ≠ r • P x := by
  have h : ContDiff ℝ 1 fun q : ℝ × ℝ => q.1 • P q.2 := contDiff_fst.smul (hP.comp contDiff_snd)
  obtain ⟨v, hv⟩ := (h.dense_compl_range_of_finrank_lt_finrank (by simp)).nonempty
  exact ⟨v, fun r x e => hv ⟨(r, x), e.symm⟩⟩

/-- **Every closed way in the spin matrices can be undone.** -/
theorem spin_loop_undone (g : Path (1 : SU2) 1) : g.Homotopic (Path.refl 1) := by
  let c : I → Fin 4 → ℝ := fun t => coord (g t)
  have hc : Continuous c := continuous_coord.comp g.continuous
  obtain ⟨P, sP, P0, P1, near⟩ := smooth_near c hc
  have cP : Continuous P := sP.continuous
  have c01 : c 1 = c 0 := by simp [c]
  -- between the two ways there is no zero
  have seg : ∀ s t : I, (1 - (s : ℝ)) • c t + (s : ℝ) • P t ≠ 0 := fun s t h => by
    have e : ∀ i, c t i = -((s : ℝ) * (P t i - c t i)) := fun i => by
      have := congrFun h i; simp at this; linarith
    have b : ∀ i, c t i ^ 2 ≤ 1 / 16 := fun i => by
      have s0 := s.2.1
      have s1 := s.2.2
      have n := abs_le.1 (near t i)
      have : |c t i| ≤ 1 / 4 := by
        rw [e i, abs_neg, abs_mul, abs_of_nonneg s0]
        calc (s : ℝ) * |P t i - c t i| ≤ 1 * (1 / 4) := mul_le_mul s1 (near t i) (abs_nonneg _) zero_le_one
          _ = 1 / 4 := one_mul _
      rw [← sq_abs]; nlinarith [abs_nonneg (c t i)]
    have u : ∑ i, c t i ^ 2 = 1 := coord_unit (g t)
    rw [Fin.sum_univ_four] at u
    linarith [b 0, b 1, b 2, b 3]
  have nP : ∀ t : I, P t ≠ 0 := fun t => by simpa using seg 1 t
  have one : ∀ (x : Fin 4 → ℝ) (h : x ≠ 0), x = c 0 → dir x h = 1 := fun x h e => by
    rw [dir_congr e h]
    exact (dir_coord (g 0) _).trans g.source
  -- the way given by polynomials
  let q : Path (1 : SU2) 1 :=
    { toFun := fun t => dir (P t) (nP t)
      continuous_toFun := continuous_dir (cP.comp continuous_subtype_val) nP
      source' := one _ _ (by simpa using P0)
      target' := one _ _ (by simpa [c01] using P1) }
  have first : g.Homotopic q := ⟨
    { toFun := fun x => dir ((1 - (x.1 : ℝ)) • c x.2 + (x.1 : ℝ) • P x.2) (seg x.1 x.2)
      continuous_toFun := continuous_dir (by fun_prop) _
      map_zero_left := fun t => by
        refine (dir_congr (y := c t) (by simp) _).trans (dir_coord (g t) _)
      map_one_left := fun t => dir_congr (by simp) _
      prop' := fun s t ht => by
        rcases ht with rfl | ht
        · refine (one _ (seg s 0) ?_).trans g.source.symm
          simp [P0, ← add_smul]
        · rw [Set.mem_singleton_iff] at ht; subst ht
          refine (one _ (seg s 1) ?_).trans g.target.symm
          simp [P1, c01, ← add_smul] }⟩
  -- it is drawn together in a direction that it misses
  obtain ⟨v, hv⟩ := missed sP
  have away : ∀ s t : I, (1 - (s : ℝ)) • P t + (s : ℝ) • v ≠ 0 := fun s t h => by
    by_cases hs : (s : ℝ) = 0
    · exact nP t (by simpa [hs] using h)
    · refine hv (-(1 - (s : ℝ)) / s) t ?_
      funext i
      have := congrFun h i
      simp at this ⊢
      field_simp
      linarith
  have K : Continuous fun x : I × I => dir ((1 - (x.1 : ℝ)) • P x.2 + (x.1 : ℝ) • v) (away x.1 x.2) := continuous_dir (by fun_prop) _
  have second : q.Homotopic (Path.refl 1) := ⟨
    { toFun := fun x => dir ((1 - (x.1 : ℝ)) • P x.2 + (x.1 : ℝ) • v) (away x.1 x.2) * (dir ((1 - (x.1 : ℝ)) • P (0 : I) + (x.1 : ℝ) • v) (away x.1 0))⁻¹
      continuous_toFun := K.mul ((K.comp (continuous_fst.prodMk continuous_const)).inv)
      map_zero_left := fun t => by
        have a : dir ((1 - ((0 : I) : ℝ)) • P (0 : I) + ((0 : I) : ℝ) • v) (away 0 0) = 1 := one _ _ (by simp [P0])
        show dir _ _ * (dir _ _)⁻¹ = _
        rw [a, inv_one, mul_one]
        exact dir_congr (by simp) _
      map_one_left := fun t => by
        show dir _ _ * (dir _ _)⁻¹ = _
        rw [dir_congr (y := v) (by simp) (away 1 t), dir_congr (y := v) (by simp) (away 1 0)]
        simp
      prop' := fun s t ht => by
        rcases ht with rfl | ht
        · show dir _ _ * (dir _ _)⁻¹ = _
          simp
        · rw [Set.mem_singleton_iff] at ht; subst ht
          show dir _ _ * (dir _ _)⁻¹ = _
          rw [dir_congr (y := (1 - (s : ℝ)) • P (0 : I) + (s : ℝ) • v) (by simp [P0, P1, c01]) (away s 1)]
          simp }⟩
  exact first.trans second

/-! ## 3. The spin matrices are in one piece and have no hole that a loop could see -/

theorem joined_one {A : SU2} (h : A ≠ minus) : Joined (1 : SU2) A := by
  have n : ∀ s : I, (1 - (s : ℝ)) • coord 1 + (s : ℝ) • coord A ≠ 0 := fun s e => by
    have s0 := s.2.1
    have u := coord_unit A
    have e' : ∀ i, (1 - (s : ℝ)) * coord 1 i + s * coord A i = 0 := fun i => by simpa using congrFun e i
    have e0 := e' 0
    have e1 := e' 1
    have e2 := e' 2
    have e3 := e' 3
    have o : coord 1 0 = 1 ∧ coord 1 1 = 0 ∧ coord 1 2 = 0 ∧ coord 1 3 = 0 := by simp [coord]
    rw [o.1] at e0; rw [o.2.1] at e1; rw [o.2.2.1] at e2; rw [o.2.2.2] at e3
    have hs : (s : ℝ) ≠ 0 := fun z => by rw [z] at e0; norm_num at e0
    have a1 : coord A 1 = 0 := by simpa [hs] using e1
    have a2 : coord A 2 = 0 := by simpa [hs] using e2
    have a3 : coord A 3 = 0 := by simpa [hs] using e3
    rw [Fin.sum_univ_four, a1, a2, a3] at u
    have a0 : coord A 0 = -1 := by
      rcases mul_self_eq_one_iff.1 (show coord A 0 * coord A 0 = 1 by linarith) with z | z
      · rw [z] at e0; linarith
      · exact z
    apply h
    have z0 : A.1 0 0 = -1 := Complex.ext (by simpa [coord] using a0) (by simpa [coord] using a1)
    have z1 : A.1 0 1 = 0 := Complex.ext (by simpa [coord] using a2) (by simpa [coord] using a3)
    obtain ⟨r1, r2⟩ := su2_row A
    exact su2_ext (by simp [z0, minus_val]) (by simp [z1, minus_val]) (by simp [r2, z1, minus_val]) (by simp [r1, z0, minus_val])
  exact ⟨{ toFun := fun s => dir _ (n s)
           continuous_toFun := continuous_dir (by fun_prop) _
           source' := (dir_congr (y := coord 1) (by simp) _).trans (dir_coord 1 _)
           target' := (dir_congr (y := coord A) (by simp) _).trans (dir_coord A _) }⟩

instance : PathConnectedSpace SU2 where
  nonempty := ⟨1⟩
  joined := by
    have all : ∀ A : SU2, Joined (1 : SU2) A := fun A => by
      by_cases h : A = minus
      · subst h
        exact ⟨⟨⟨fun t => spinZ (2 * π * t), continuous_spinZ.comp (by fun_prop)⟩, by simp [spinZ_zero], by simp [spinZ_full]⟩⟩
      · exact joined_one h
    exact fun A B => (all A).symm.trans (all B)

/-- **The spin matrices are simply connected.** -/
instance : SimplyConnectedSpace SU2 := by
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun A γ => ?_⟩
  let g : Path (1 : SU2) 1 := ⟨⟨fun t => γ t * A⁻¹, by fun_prop⟩, by simp, by simp⟩
  obtain ⟨H⟩ := spin_loop_undone g
  exact ⟨{ toFun := fun x => H x * A
           continuous_toFun := by fun_prop
           map_zero_left := fun t => by simp [g]
           map_one_left := fun t => by simp
           prop' := fun s t ht => by
            have := H.prop' s t ht
            rcases ht with rfl | ht
            · simp
            · rw [Set.mem_singleton_iff] at ht; subst ht; simp }⟩

/-! ## 4. Two kinds of closed ways of turning -/

/-- Two closed ways of turning whose spin matrices end at the same place can be moved into one another. -/
theorem same_end (γ δ : Path (1 : SO3) 1) (h : cover_is_covering.isCoveringMap.liftPath γ 1 (by simp) 1 = cover_is_covering.isCoveringMap.liftPath δ 1 (by simp) 1) : γ.Homotopic δ := by
  have cov := cover_is_covering.isCoveringMap
  let G : Path (1 : SU2) (cov.liftPath γ 1 (by simp) 1) := ⟨cov.liftPath γ 1 (by simp), cov.liftPath_zero .., rfl⟩
  let D : Path (1 : SU2) (cov.liftPath γ 1 (by simp) 1) := ⟨cov.liftPath δ 1 (by simp), cov.liftPath_zero .., h.symm⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic G D
  have eG : ∀ t, cover (G t) = γ t := fun t => congrFun (cov.liftPath_lifts γ 1 (by simp)) t
  have eD : ∀ t, cover (D t) = δ t := fun t => congrFun (cov.liftPath_lifts δ 1 (by simp)) t
  exact ⟨{ toFun := fun x => cover (H x)
           continuous_toFun := continuous_cover.comp H.continuous
           map_zero_left := fun t => by simpa using eG t
           map_one_left := fun t => by simpa using eD t
           prop' := fun s t ht => by
            have := H.eq_fst s ht
            show cover (H (s, t)) = γ t
            rw [this]; exact eG t }⟩

/-- **Every closed way of turning is the belt without a turn or the belt with one full turn**, and not both. -/
theorem two_kinds (γ : Path (1 : SO3) 1) : (γ.Homotopic (Path.refl 1) ∨ γ.Homotopic (turns 1)) ∧ ¬ (γ.Homotopic (Path.refl 1) ∧ γ.Homotopic (turns 1)) := by
  refine ⟨?_, fun h => one_held_two_free.1 (h.2.symm.trans h.1)⟩
  have cov := cover_is_covering.isCoveringMap
  have e : cover (cov.liftPath γ 1 (by simp) 1) = 1 := (congrFun (cov.liftPath_lifts γ 1 (by simp)) 1).trans γ.target
  rcases (cover_eq_one_iff _).1 e with h | h
  · left
    rw [← turns_zero]
    exact same_end _ _ (by rw [h, lift_end, zpow_zero])
  · right
    exact same_end _ _ (by rw [h, lift_end, zpow_one])

/-- **`π₁(SO(3))` has two elements.** -/
theorem two_loops : Nat.card (FundamentalGroup SO3 1) = 2 := by
  refine Nat.card_eq_two_iff.2 ⟨Path.Homotopic.Quotient.mk (Path.refl 1), Path.Homotopic.Quotient.mk (turns 1), fun h => one_held_two_free.1 (Quotient.exact h).symm, ?_⟩
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨γ⟩ := x
  rcases (two_kinds γ).1 with h | h
  · exact .inl (Quotient.sound h)
  · exact .inr (Quotient.sound h)

/-- **No third of a turn**: a phase that a closed way of turning picks up, if the phases of two ways done in turn are multiplied, is `1` or `−1`. So a phase whose cube is one is `1`. This is for a body without a symmetry; for the others see `body_phase`. -/
theorem no_third (χ : FundamentalGroup SO3 1 →* ℂˣ) (g : FundamentalGroup SO3 1) : χ g ^ 2 = 1 ∧ (χ g ^ 3 = 1 → χ g = 1) := by
  have h : χ g ^ 2 = 1 := by rw [← map_pow, ← two_loops, pow_card_eq_one', map_one]
  exact ⟨h, fun h3 => by rwa [pow_succ, h, one_mul] at h3⟩

end RH.DiracBelt

#print axioms RH.DiracBelt.spin_loop_undone
#print axioms RH.DiracBelt.two_kinds
#print axioms RH.DiracBelt.two_loops
#print axioms RH.DiracBelt.no_third
