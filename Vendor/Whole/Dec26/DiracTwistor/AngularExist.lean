import Vendor.Whole.Dec26.DiracTwistor.AngularHilbert

/-!
# A disturbed symmetric map keeps a value near each of its values

Tom, 2026-12-26: "push it and chase". The first of the three open things: with spin, does each whole number still have a value of the electron's constant near it.

`exists_limit_value`: `T` is symmetric on a dense space that is an increasing union of finite-dimensional pieces it keeps, and its values grow from piece to piece. `B` is bounded and symmetric with `‖B x‖ ≤ b ‖x‖`. Then
near each value `λ` of `T` there is an `ℓ`, `|ℓ − λ| ≤ b`, and a vector `S` of length one that is a limit of vectors `sₙ` of the dense space with `T sₙ → ℓ S + B S`.

On each finite piece `T` with `B` cut down to the piece has a value near `λ` (`exists_value_near`); the growth of the values holds the vectors together, so that some of them converge (`tail_small`). Nothing here is about
the hole.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open scoped InnerProductSpace
open Filter Topology

/-- On a finite-dimensional space: a vector that a symmetric map almost multiplies by `l` shows a value near `l`. -/
theorem exists_value_near {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {A : V →ₗ[ℂ] V} (hA : A.IsSymmetric) {l b : ℝ} {x : V} (hx : x ≠ 0)
    (h : ‖A x - (l : ℂ) • x‖ ≤ b * ‖x‖) : ∃ ν : ℝ, ∃ v ≠ 0, A v = (ν : ℂ) • v ∧ |ν - l| ≤ b := by
  by_contra hcon
  push Not at hcon
  have hb : 0 ≤ b := by
    by_contra hb
    have := norm_nonneg (A x - (l : ℂ) • x)
    nlinarith [norm_pos_iff.2 hx]
  set e := hA.eigenvectorBasis rfl
  have hval : ∀ i, b < |hA.eigenvalues rfl i - l| := fun i => hcon _ (e i) (e.orthonormal.ne_zero i) (hA.apply_eigenvectorBasis rfl i)
  have hin : ∀ i, ⟪e i, A x - (l : ℂ) • x⟫_ℂ = ((hA.eigenvalues rfl i - l : ℝ) : ℂ) * ⟪e i, x⟫_ℂ := fun i => by
    rw [inner_sub_right, ← hA (e i) x, show A (e i) = _ from hA.apply_eigenvectorBasis rfl i, inner_smul_left, inner_smul_right]
    simp; ring
  have h2 : ‖A x - (l : ℂ) • x‖ ^ 2 ≤ (b * ‖x‖) ^ 2 := by gcongr
  rw [mul_pow, ← e.sum_sq_norm_inner_right, ← e.sum_sq_norm_inner_right, Finset.mul_sum] at h2
  refine absurd h2 (not_le.2 ?_)
  obtain ⟨i, hi⟩ : ∃ i, ⟪e i, x⟫_ℂ ≠ 0 := by
    by_contra hz
    push Not at hz
    have := e.sum_sq_norm_inner_right x
    simp only [hz, norm_zero] at this
    exact hx (norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 (by simpa using this.symm)))
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · rw [hin, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    have := (hval j).le
    gcongr
  · rw [hin, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    have h3 := hval i
    have h4 : 0 < ‖⟪e i, x⟫_ℂ‖ := norm_pos_iff.2 hi
    gcongr

section Dense

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {E : Type*} [AddCommGroup E] [Module ℂ E] {ι : E →ₗ[ℂ] H} {T : E →ₗ[ℂ] E}

/-- `symm_lower` on a finite-dimensional piece that the map keeps. -/
theorem stable_lower (hι : Function.Injective ι) (hsym : ∀ x y, ⟪ι (T x), ι y⟫_ℂ = ⟪ι x, ι (T y)⟫_ℂ) (X : Submodule ℂ E) [FiniteDimensional ℂ X] (hX : ∀ x ∈ X, T x ∈ X) {l δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ ν : ℝ, (∃ v ∈ X, v ≠ 0 ∧ T v = (ν : ℂ) • v) → δ ≤ |ν - l|) {x : E} (hx : x ∈ X) : δ * ‖ι x‖ ≤ ‖ι (T x - (l : ℂ) • x)‖ := by
  let j : X →ₗ[ℂ] H := ι ∘ₗ X.subtype
  have hj : Function.Injective j := hι.comp X.injective_subtype
  let e : X ≃ₗ[ℂ] LinearMap.range j := LinearEquiv.ofInjective j hj
  let T' : X →ₗ[ℂ] X := T.restrict hX
  let A : LinearMap.range j →ₗ[ℂ] LinearMap.range j := e.toLinearMap ∘ₗ T' ∘ₗ e.symm.toLinearMap
  have he : ∀ y : X, ((e y : LinearMap.range j) : H) = ι (y : E) := fun y => rfl
  have hAe : ∀ y : X, A (e y) = e (T' y) := fun y => by simp [A]
  have hA : A.IsSymmetric := fun u v => by
    obtain ⟨u, rfl⟩ := e.surjective u
    obtain ⟨v, rfl⟩ := e.surjective v
    rw [hAe, hAe, Submodule.coe_inner, Submodule.coe_inner, he, he, he, he]
    exact hsym _ _
  have hv : ∀ ν : ℝ, (∃ v ≠ 0, A v = (ν : ℂ) • v) → δ ≤ |ν - l| := fun ν ⟨v, h0, h1⟩ => by
    obtain ⟨v, rfl⟩ := e.surjective v
    rw [hAe, ← map_smul] at h1
    refine hδ ν ⟨(v : E), v.2, fun h => h0 ?_, congrArg Subtype.val (e.injective h1)⟩
    rw [show v = 0 from Subtype.ext h, map_zero]
  have := symm_lower hA hδ0 hv (e ⟨x, hx⟩)
  rw [hAe, ← map_smul, ← map_sub, Submodule.coe_norm, Submodule.coe_norm, he, he] at this
  exact this

variable {F : ℕ → Submodule ℂ E}

/-- **The tail is small**: a vector is within `‖T x‖/m` of the `m`-th piece, if the values beyond that piece are at least `m`. -/
theorem tail_small (hι : Function.Injective ι) (hsym : ∀ x y, ⟪ι (T x), ι y⟫_ℂ = ⟪ι x, ι (T y)⟫_ℂ) (hfin : ∀ n, FiniteDimensional ℂ (F n)) (hF : ∀ n, ∀ x ∈ F n, T x ∈ F n) (hcov : ∀ x, ∃ n, x ∈ F n)
    (hgrow : ∀ m : ℕ, ∀ ν : ℝ, ∀ v : E, v ≠ 0 → T v = (ν : ℂ) • v → (∀ y ∈ F m, ⟪ι y, ι v⟫_ℂ = 0) → (m : ℝ) ≤ |ν|) (m : ℕ) (x : E) :
    ∃ y ∈ F m, ‖ι y‖ ≤ ‖ι x‖ ∧ m * ‖ι x - ι y‖ ≤ ‖ι (T x)‖ := by
  have := hfin m
  let W : Submodule ℂ H := (F m).map ι
  have : FiniteDimensional ℂ W := inferInstanceAs (FiniteDimensional ℂ ((F m).map ι))
  obtain ⟨y, hy, hyW⟩ : ∃ y ∈ F m, ι y = W.starProjection (ι x) := W.starProjection_apply_mem (ι x)
  refine ⟨y, hy, by rw [hyW]; exact W.norm_starProjection_apply_le _, ?_⟩
  have horth : ∀ w ∈ F m, ⟪ι w, ι (x - y)⟫_ℂ = 0 := fun w hw => by
    rw [map_sub, hyW]
    exact (Submodule.mem_orthogonal _ _).1 (W.sub_starProjection_mem_orthogonal (ι x)) _ ⟨w, hw, rfl⟩
  obtain ⟨n, hn⟩ := hcov (x - y)
  have := hfin n
  let X : Submodule ℂ E :=
    { carrier := {z | z ∈ F n ∧ ∀ w ∈ F m, ⟪ι w, ι z⟫_ℂ = 0}
      add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨(F n).add_mem h1 h3, fun w hw => by rw [map_add, inner_add_right, h2 w hw, h4 w hw, add_zero]⟩
      zero_mem' := ⟨(F n).zero_mem, fun w _ => by rw [map_zero, inner_zero_right]⟩
      smul_mem' := fun c z ⟨h1, h2⟩ => ⟨(F n).smul_mem c h1, fun w hw => by rw [map_smul, inner_smul_right, h2 w hw, mul_zero]⟩ }
  have hXn : X ≤ F n := fun z hz => hz.1
  have : FiniteDimensional ℂ X := Submodule.finiteDimensional_of_le hXn
  have hX : ∀ z ∈ X, T z ∈ X := fun z hz => ⟨hF n z hz.1, fun w hw => by rw [← hsym]; exact hz.2 _ (hF m w hw)⟩
  have low := stable_lower hι hsym X hX (l := 0) (δ := m) (Nat.cast_nonneg m) (fun ν ⟨v, hv, h0, h1⟩ => by rw [sub_zero]; exact hgrow m ν v h0 h1 hv.2) (x := x - y) ⟨hn, horth⟩
  rw [Complex.ofReal_zero, zero_smul, sub_zero, map_sub] at low
  refine low.trans (le_of_sq_le_sq ?_ (norm_nonneg _))
  have h0 : ⟪ι (T y), ι (T (x - y))⟫_ℂ = 0 := by rw [← hsym]; exact horth _ (hF m _ (hF m y hy))
  have h1 : ι (T x) = ι (T y) + ι (T (x - y)) := by rw [← map_add, ← map_add, add_sub_cancel]
  rw [h1, @norm_add_sq ℂ, h0, map_zero, mul_zero, add_zero]
  linarith [sq_nonneg ‖ι (T y)‖]

/-- **A disturbed map keeps a value near each of its values**, in the limit of the finite pieces. -/
theorem exists_limit_value [CompleteSpace H] (hι : Function.Injective ι) (hsym : ∀ x y, ⟪ι (T x), ι y⟫_ℂ = ⟪ι x, ι (T y)⟫_ℂ) (hmono : Monotone F) (hfin : ∀ n, FiniteDimensional ℂ (F n))
    (hF : ∀ n, ∀ x ∈ F n, T x ∈ F n) (hcov : ∀ x, ∃ n, x ∈ F n) (hdense : Dense (Set.range ι))
    (hgrow : ∀ m : ℕ, ∀ ν : ℝ, ∀ v : E, v ≠ 0 → T v = (ν : ℂ) • v → (∀ y ∈ F m, ⟪ι y, ι v⟫_ℂ = 0) → (m : ℝ) ≤ |ν|) (B : H →L[ℂ] H) (hBs : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hB : ∀ x, ‖B x‖ ≤ b * ‖x‖) {lam : ℝ} {x₀ : E} (hx₀ : x₀ ≠ 0) (hT : T x₀ = (lam : ℂ) • x₀) :
    ∃ (l : ℝ) (S : H) (s : ℕ → E), |l - lam| ≤ b ∧ ‖S‖ = 1 ∧ Tendsto (fun n => ι (s n)) atTop (𝓝 S) ∧ Tendsto (fun n => ι (T (s n))) atTop (𝓝 ((l : ℂ) • S + B S)) := by
  let W : ℕ → Submodule ℂ H := fun n => (F n).map ι
  have hWf : ∀ n, FiniteDimensional ℂ (W n) := fun n => by have := hfin n; exact inferInstanceAs (FiniteDimensional ℂ ((F n).map ι))
  obtain ⟨n₀, hn₀⟩ := hcov x₀
  -- a value on each finite piece
  have step : ∀ n, n₀ ≤ n → ∃ (ν : ℝ) (x : E), x ∈ F n ∧ ‖ι x‖ = 1 ∧ |ν - lam| ≤ b ∧ ι (T x) = (ν : ℂ) • ι x + (W n).starProjection (B (ι x)) := fun n hn => by
    have := hfin n
    have := hWf n
    let j : F n →ₗ[ℂ] H := ι ∘ₗ (F n).subtype
    have hj : Function.Injective j := hι.comp (F n).injective_subtype
    have hr : LinearMap.range j = W n := by rw [LinearMap.range_comp, Submodule.range_subtype]
    let e : F n ≃ₗ[ℂ] W n := (LinearEquiv.ofInjective j hj).trans (LinearEquiv.ofEq _ _ hr)
    have he : ∀ y : F n, ((e y : W n) : H) = ι (y : E) := fun y => rfl
    let T' : F n →ₗ[ℂ] F n := T.restrict (hF n)
    let P : W n →ₗ[ℂ] W n := ((W n).orthogonalProjectionOnto.comp (B.comp (W n).subtypeL)).toLinearMap
    have hP : ∀ w : W n, ((P w : W n) : H) = (W n).starProjection (B (w : H)) := fun w => rfl
    let A : W n →ₗ[ℂ] W n := e.toLinearMap ∘ₗ T' ∘ₗ e.symm.toLinearMap - P
    have hAe : ∀ y : F n, ((A (e y) : W n) : H) = ι (T y) - (W n).starProjection (B (ι y)) := fun y => by
      show ((e (T' (e.symm (e y))) - P (e y) : W n) : H) = _
      rw [e.symm_apply_apply, Submodule.coe_sub, hP, he, he]
      rfl
    have hA : A.IsSymmetric := fun u v => by
      obtain ⟨u, rfl⟩ := e.surjective u
      obtain ⟨v, rfl⟩ := e.surjective v
      rw [Submodule.coe_inner, Submodule.coe_inner, hAe, hAe, he, he, inner_sub_left, inner_sub_right, hsym, Submodule.inner_starProjection_left_eq_right, ← Submodule.inner_starProjection_left_eq_right,
        ← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 (show ι (u : E) ∈ W n from ⟨u, u.2, rfl⟩), Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.2 (show ι (v : E) ∈ W n from ⟨v, v.2, rfl⟩), hBs]
    have hmem : x₀ ∈ F n := hmono hn hn₀
    have hx : e ⟨x₀, hmem⟩ ≠ 0 := fun h => hx₀ (congrArg Subtype.val (e.map_eq_zero_iff.1 h))
    obtain ⟨ν, v, hv0, hv, hν⟩ := exists_value_near hA (l := lam) (b := b) hx (by
      rw [Submodule.coe_norm, Submodule.coe_norm, Submodule.coe_sub, Submodule.coe_smul, hAe, he, hT, map_smul]
      rw [show (lam : ℂ) • ι x₀ - (W n).starProjection (B (ι x₀)) - (lam : ℂ) • ι x₀ = -(W n).starProjection (B (ι x₀)) by abel, norm_neg]
      exact ((W n).norm_starProjection_apply_le _).trans (hB _))
    obtain ⟨y, rfl⟩ := e.surjective v
    have hy0 : ‖ι (y : E)‖ ≠ 0 := fun h => hv0 (Subtype.ext (by rw [he]; exact norm_eq_zero.1 h))
    have h1 := congrArg Subtype.val hv
    rw [hAe, Submodule.coe_smul, he] at h1
    refine ⟨ν, ((‖ι (y : E)‖ : ℂ))⁻¹ • (y : E), (F n).smul_mem _ y.2, ?_, hν, ?_⟩
    · rw [map_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hy0]
    · rw [map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_comm, ← smul_add, ← h1, sub_add_cancel]
  choose ν x hxF hx1 hν hx using fun n => step (n₀ + n) (Nat.le_add_right _ _)
  -- the images under `T` are bounded
  set C := |lam| + b + b with hC
  have hC0 : 0 ≤ C := by positivity
  have hTb : ∀ n, ‖ι (T (x n))‖ ≤ C := fun n => by
    rw [hx]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(ν n : ℂ) • ι (x n)‖ ≤ |lam| + b := by
      rw [norm_smul, hx1, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have := abs_sub_abs_le_abs_sub (ν n) lam
      linarith [hν n]
    have := hWf (n₀ + n)
    have h2 := ((W (n₀ + n)).norm_starProjection_apply_le (B (ι (x n)))).trans (hB (ι (x n)))
    rw [hx1, mul_one] at h2
    linarith
  -- so they lie in a compact set
  let K : Set H := {z | ∃ y : E, ι y = z ∧ ‖ι y‖ ≤ 1 ∧ ‖ι (T y)‖ ≤ C}
  have hK : TotallyBounded K := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (C / (ε / 2))
    have hm0 : (0 : ℝ) < m := (div_nonneg hC0 (by positivity)).trans_lt hm
    have := hWf m
    have hball : TotallyBounded (Subtype.val '' (Metric.closedBall (0 : W m) 1)) := ((isCompact_closedBall (0 : W m) 1).image continuous_subtype_val).totallyBounded
    obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.1 hball (ε / 2) (by positivity)
    refine ⟨t, ht, ?_⟩
    rintro _ ⟨y, rfl, h1, h2⟩
    obtain ⟨y', hy', h3, h4⟩ := tail_small hι hsym hfin hF hcov hgrow m y
    have h5 : ι y' ∈ Subtype.val '' (Metric.closedBall (0 : W m) 1) := ⟨⟨ι y', y', hy', rfl⟩, by rw [mem_closedBall_zero_iff, Submodule.coe_norm]; exact h3.trans h1, rfl⟩
    obtain ⟨c, hc, hd⟩ := Set.mem_iUnion₂.1 (hcover h5)
    refine Set.mem_iUnion₂.2 ⟨c, hc, ?_⟩
    rw [Metric.mem_ball] at hd ⊢
    have h6 : ‖ι y - ι y'‖ < ε / 2 := by
      have h7 : C < m * (ε / 2) := by rwa [div_lt_iff₀ (by positivity)] at hm
      by_contra h8
      push Not at h8
      nlinarith [mul_le_mul_of_nonneg_left h8 hm0.le]
    calc dist (ι y) c ≤ dist (ι y) (ι y') + dist (ι y') c := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by rw [dist_eq_norm]; exact add_lt_add h6 hd
      _ = ε := by ring
  have hKc : IsCompact (closure K) := hK.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨⟨S, l⟩, ⟨_, hl⟩, φ, hφ, hlim⟩ := (hKc.prod (isCompact_Icc (a := lam - b) (b := lam + b))).tendsto_subseq (x := fun n => (ι (x n), ν n)) fun n =>
    ⟨subset_closure ⟨x n, rfl, (hx1 n).le, hTb n⟩, by have := abs_le.1 (hν n); constructor <;> linarith⟩
  have l1 : Tendsto (fun n => ι (x (φ n))) atTop (𝓝 S) := (continuous_fst.tendsto _).comp hlim
  have l2 : Tendsto (fun n => ν (φ n)) atTop (𝓝 l) := (continuous_snd.tendsto _).comp hlim
  refine ⟨l, S, fun n => x (φ n), by rw [abs_le]; constructor <;> linarith [hl.1, hl.2], ?_, l1, ?_⟩
  · have h1 := l1.norm
    simp only [hx1] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1 |>.symm
  · simp only [hx]
    refine ((Complex.continuous_ofReal.tendsto l).comp l2 |>.smul l1).add ?_
    -- the projections of `B S`
    have hWm : Monotone W := fun p q hpq => Submodule.map_mono (hmono hpq)
    have hBl : Tendsto (fun n => B (ι (x (φ n)))) atTop (𝓝 (B S)) := (B.continuous.tendsto S).comp l1
    have hidx : Tendsto (fun n => n₀ + φ n) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_left _ _) hφ.tendsto_atTop
    have hproj : ∀ z : H, Tendsto (fun n => (W n).starProjection z) atTop (𝓝 z) := fun z => by
      refine Submodule.starProjection_tendsto_self W hWm z ?_
      rw [top_le_iff, ← Submodule.dense_iff_topologicalClosure_eq_top]
      refine hdense.mono ?_
      rintro _ ⟨y, rfl⟩
      obtain ⟨n, hn⟩ := hcov y
      exact Submodule.mem_iSup_of_mem n ⟨y, hn, rfl⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (g := fun n => ‖B (ι (x (φ n))) - B S‖ + ‖(W (n₀ + φ n)).starProjection (B S) - B S‖) (fun n => ?_) ?_
    · have e : (W (n₀ + φ n)).starProjection (B (ι (x (φ n)))) - B S = (W (n₀ + φ n)).starProjection (B (ι (x (φ n))) - B S) + ((W (n₀ + φ n)).starProjection (B S) - B S) := by rw [map_sub]; abel
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add ((W (n₀ + φ n)).norm_starProjection_apply_le _) le_rfl)
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hBl).add (tendsto_iff_norm_sub_tendsto_zero.1 ((hproj (B S)).comp hidx))

end Dense

end RH.DiracTwistor
